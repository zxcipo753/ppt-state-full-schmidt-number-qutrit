module

public import Qutrit.Kernel

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def cellKernel (x y : ℝ) : Matrix (↥cell) (Fin 7) ℂ :=
  of fun t k => kEntry x y t.val k

def cellWeight (t : ↥cell) : ℝ := omegaWeight t.val

theorem select_degree (x y : ℝ) (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ 8) (hb : 0 ≤ b ∧ b ≤ 8)
    (z : ℂ) :
    (∑ i ∈ range 9, ∑ j ∈ range 9, (x : ℂ)^i * ((y : ℂ)^j *
      if (a,b) = ((i : ℤ),(j : ℤ)) then z else 0)) =
    (x : ℂ)^a * ((y : ℂ)^b * z) := by
  rw [sum_eq_single_of_mem a.toNat (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem b.toNat (mem_range.mpr (by omega))]
    · rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb.1,
        ite_eq_left rfl]
    · intro j _ hj
      simp [show b ≠ (j : ℤ) by omega]
  · intro i _ hi
    simp [show a ≠ (i : ℤ) by omega]

theorem gram_site {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k l : Fin 7)
    (t : Point) (ht : t ∈ cell) :
    (∑ i ∈ range 9, ∑ j ∈ range 9, (x : ℂ)^i * ((y : ℂ)^j *
      if freeSite k + freeSite l - (t+t) = ((i:ℤ),(j:ℤ)) then
        ((omegaWeight t * paths t k * paths t l : ℤ) : ℂ) else 0)) =
    star (kEntry x y t k) * (omegaWeight t : ℂ) * kEntry x y t l := by
  by_cases hk : paths t k = 0
  · simp [hk, kEntry]
  by_cases hl : paths t l = 0
  · simp [hl, kEntry]
  have h1 := path_support t ht k hk
  have h2 := path_support t ht l hl
  rw [show freeSite k + freeSite l - (t+t) =
    (((freeSite k).1-t.1)+((freeSite l).1-t.1), ((freeSite k).2-t.2)+((freeSite l).2-t.2))
    by ext <;> simp <;> omega]
  rw [select_degree x y _ _ (by omega) (by omega),
    zpow_add₀ (by exact_mod_cast hx.ne' : (x : ℂ) ≠ 0),
    zpow_add₀ (by exact_mod_cast hy.ne' : (y : ℂ) ≠ 0)]
  simp [kEntry, star_zpow₀]
  ring

theorem gram_factor {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    polynomial gramCoeff x y = (cellKernel x y)ᴴ * weights cellWeight * cellKernel x y := by
  ext k l : 1
  rw [Matrix.mul_apply]
  simp only [polynomial, evalAxis, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.ofReal_pow, gramCoeff, of_apply, Finset.mul_sum, weights,
    mul_diagonal, conjTranspose_apply, cellKernel, cellWeight, Complex.ofReal_intCast]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  rw [sum_subtype cell (p := fun t => t ∈ cell) (fun _ => Iff.rfl)]
  exact sum_congr rfl fun t _ => gram_site hx hy k l t.val t.property

theorem weighted_mass (u : Point → ℂ) :
    (∑ t ∈ cell, (omegaWeight t : ℝ) * ‖u t‖^2) =
      100 * patchMass rim u - 94 * patchMass inner u := by
  have hr : cell.filter (· ∈ rim) = rim := by decide
  have hi : cell.filter (· ∈ inner) = inner := by decide
  unfold patchMass
  conv_rhs => rw [← hr, ← hi, sum_filter, sum_filter, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases h : t ∈ rim
  · have hn := disjoint_left.mp geometry_small.2.2.symm h
    simp [omegaWeight, h, hn]
  · by_cases g : t ∈ inner <;> simp [omegaWeight, h, g]

theorem gram_mass {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (u : Point → ℂ)
    (hu : realRec x y u) :
    quad (polynomial gramCoeff x y) (u ∘ freeSite) =
      100 * patchMass rim u - 94 * patchMass inner u := by
  rw [gram_factor hx hy, quad_pull, quad_weights, ← weighted_mass,
    sum_subtype cell (p := fun t => t ∈ cell) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro t _
  rw [kernel_identity hx hy u hu t.val t.property]
  rfl

end Qutrit
