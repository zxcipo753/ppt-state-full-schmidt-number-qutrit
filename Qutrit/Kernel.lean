module

public import Qutrit.Net

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

set_option maxRecDepth 200000 in
theorem path_support : ∀ t ∈ cell, ∀ k : Fin 7, paths t k ≠ 0 →
    0 ≤ (freeSite k).1 - t.1 ∧ (freeSite k).1 - t.1 ≤ 4 ∧
    0 ≤ (freeSite k).2 - t.2 ∧ (freeSite k).2 - t.2 ≤ 4 := by
  rw [paths_eq_fast]
  decide

set_option maxRecDepth 200000 in
theorem path_step : ∀ p ∈ triangles, ∀ k : Fin 7,
    paths p k = -paths (p + step 1) k - paths (p + step 2) k := by
  rw [paths_eq_fast]
  decide

theorem path_free : ∀ i k : Fin 7, paths (freeSite i) k = if i = k then 1 else 0 := by
  rw [paths_eq_fast]
  decide

def kEntry (x y : ℝ) (t : Point) (k : Fin 7) : ℂ :=
  (paths t k : ℂ) * (x : ℂ) ^ ((freeSite k).1 - t.1) * (y : ℂ) ^ ((freeSite k).2 - t.2)

def synthesis (x y : ℝ) (v : Fin 7 → ℂ) (t : Point) :=
  ∑ k, kEntry x y t k * v k

theorem free_values (x y : ℝ) (v : Fin 7 → ℂ) (i : Fin 7) :
    synthesis x y v (freeSite i) = v i := by
  unfold synthesis
  rw [sum_eq_single i]
  · simp [kEntry, path_free]
  · intro k _ h
    simp [kEntry, path_free, Ne.symm h]
  · simp

theorem entry_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Point)
    (hp : p ∈ triangles) (k : Fin 7) :
    kEntry x y p k = -(x : ℂ) * kEntry x y (p + step 1) k -
      (y : ℂ) * kEntry x y (p + step 2) k := by
  have inc (z : ℂ) (hz : z ≠ 0) (a b : ℤ) :
      z ^ (a-b) = z ^ (a-(b+1)) * z := by
    rw [← zpow_add_one₀ hz, show a-(b+1)+1 = a-b by omega]
  simp only [kEntry, path_step p hp, Int.cast_sub, Int.cast_neg]
  simp [step]
  rw [inc x (by exact_mod_cast hx.ne') _ p.1, inc y (by exact_mod_cast hy.ne') _ p.2]
  ring

def realRec (x y : ℝ) (u : Point → ℂ) : Prop :=
  ∀ p ∈ triangles, u p = -(x : ℂ) * u (p + step 1) - (y : ℂ) * u (p + step 2)

theorem synthesis_rec {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (v : Fin 7 → ℂ) :
    realRec x y (synthesis x y v) := by
  intro p hp
  simp only [synthesis, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [entry_step hx hy p hp]
  ring

theorem kernel_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (u : Point → ℂ)
    (hu : realRec x y u) (t : Point) (ht : t ∈ cell) :
    u t = synthesis x y (u ∘ freeSite) t := by
  have hh := synthesis_rec hx hy (u ∘ freeSite)
  suffices ∀ n : ℕ, ∀ s ∈ cell, axis 0 s < (n : ℤ) - 2 →
      u s = synthesis x y (u ∘ freeSite) s from
    this 5 t ht (by have := axis_bounds ht 0; omega)
  intro n
  induction n with
  | zero =>
    intro s hs h
    have := axis_bounds hs 0
    omega
  | succ n ih =>
    intro s hs h
    by_cases hp : s ∈ triangles
    · have hs' (i : Row) (hi : i ≠ 0) : axis 0 (s + step i) < (n : ℤ) - 2 := by
        have he := step_drop s 0 i hi
        rw [show step 0 = 0 by rfl, add_zero] at he
        omega
      rw [hu s hp, hh s hp, ih _ (vertex_mem hp 1) (hs' 1 (by decide)),
        ih _ (vertex_mem hp 2) (hs' 2 (by decide))]
    · have hf := mem_sdiff.mpr ⟨hs,hp⟩
      rw [← free_order] at hf
      obtain ⟨i, _, rfl⟩ := mem_image.mp hf
      exact (free_values x y (u ∘ freeSite) i).symm

end Qutrit
