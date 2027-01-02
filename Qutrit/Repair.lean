module

public import Qutrit.Hexagon

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def loss (Y r : ℝ) := 200*Y*r + 10000*r^2

theorem active_subset (a : Row → ℂ) : active a ⊆ rim := filter_subset _ _

theorem patch_l1 (u : Point → ℂ) {Y : ℝ} (hY : 0 ≤ Y) (hu : patchMass cell u ≤ Y^2) :
    (∑ s ∈ cell, ‖u s‖) ≤ 5 * Y := by
  have h := sum_mul_sq_le_sq_mul_sq cell (fun _ => (1 : ℝ)) (fun s => ‖u s‖)
  simp only [one_mul, one_pow, sum_const, local_counts.1, nsmul_eq_mul, mul_one] at h
  unfold patchMass at hu
  norm_num at h
  nlinarith [sq_nonneg Y]

theorem perturb_score (a : Row → ℂ) (u v : Point → ℂ) {Y r : ℝ} (hY : 0 ≤ Y) (hr : 0 ≤ r)
    (hu : patchMass cell u ≤ Y^2) (hv : ∀ s, ‖v s - u s‖ ≤ 15*r) :
    score a v - score a u ≤ loss Y r := by
  let f := fun s => 30*r*‖u s‖ + (15*r)^2
  have hf (s) : 0 ≤ f s := by unfold f; positivity
  have h1 : patchMass (active a) v - patchMass (active a) u ≤ ∑ s ∈ active a, f s := by
    unfold patchMass
    rw [← sum_sub_distrib]
    refine sum_le_sum fun s _ => ?_
    have h := (norm_sub_norm_le _ _).trans (hv s)
    unfold f
    nlinarith [norm_nonneg (v s), norm_nonneg (u s)]
  have h2 : 94/100*(patchMass inner u - patchMass inner v) ≤ ∑ s ∈ inner, f s := by
    unfold patchMass
    rw [← sum_sub_distrib, Finset.mul_sum]
    refine sum_le_sum fun s _ => ?_
    have h := norm_sub_norm_le (u s) (v s)
    rw [norm_sub_rev] at h
    have hb := h.trans (hv s)
    have hsq := sq_nonneg (‖v s‖ - ‖u s‖)
    have hx := mul_le_mul_of_nonneg_right hb (norm_nonneg (u s))
    unfold f
    nlinarith [mul_nonneg hr (norm_nonneg (u s))]
  have hd : Disjoint inner (active a) := geometry_small.2.2.mono_right (active_subset a)
  have hs : inner ∪ active a ⊆ cell :=
    union_subset geometry_small.1 ((active_subset a).trans geometry_small.2.1)
  have h3 : (∑ s ∈ inner ∪ active a, f s) ≤ ∑ s ∈ cell, f s :=
    sum_le_sum_of_subset_of_nonneg hs fun s _ _ => hf s
  rw [sum_union hd] at h3
  have h4 : (∑ s ∈ cell, f s) ≤ loss Y r := by
    unfold f loss
    rw [sum_add_distrib, ← Finset.mul_sum, sum_const, local_counts.1, nsmul_eq_mul]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (patch_l1 u hY hu) hr, mul_nonneg hY hr]
  unfold score
  linarith

theorem repair (hex : ExactCell) (a : Row → ℂ) (u : Point → ℂ) (ha : unitRow a)
    {Y r : ℝ} (hY : 0 ≤ Y) (hr : 0 ≤ r) (hu : patchMass cell u ≤ Y^2)
    (he : ∀ p ∈ triangles, ‖relation a u p‖ ≤ r) :
    -loss Y r ≤ score a u := by
  obtain ⟨j, hj⟩ := ha.2
  obtain ⟨v, hv, hm⟩ := repair_stage a u j hj ha.1 hr he 4
  have hv' : ∀ s, ‖v s - u s‖ ≤ 15*r := by
    intro s
    convert hv s using 1
    norm_num
  have h0 := hex a v ha fun p hp => hm p hp (by have := axis_bounds (vertex_mem hp j) j; omega)
  linarith [perturb_score a u v hY hr hu hv']

theorem segment (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    r + r^k ≤ 1 + r^(k+1) := by
  rw [pow_succ]
  rcases le_total r 1 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_one₀ hr h (n := k)))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (one_le_pow₀ h (n := k)))]

end Qutrit
