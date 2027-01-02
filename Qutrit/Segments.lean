module

public import Qutrit.Repair

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

theorem four_sites {r a b c d : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (h : b = r*a) (i : c = r*b) (j : d = r*c) : b+c ≤ a+d := by
  rw [j, i, h]
  have hf := mul_le_mul_of_nonneg_right (segment r hr 2) ha
  norm_num at hf
  linarith only [hf]

theorem five_sites {r a b c d e : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (h : b = r*a) (i : c = r*b) (j : d = r*c) (k : e = r*d) : b+d ≤ a+e := by
  rw [k, j, i, h]
  have hf := mul_le_mul_of_nonneg_right (segment r hr 3) ha
  norm_num at hf
  linarith only [hf]

theorem active_pair (a : Row → ℂ) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : a 2 = 0) :
    active a = {(-1,-1), (2,-1), (-2,0), (2,0), (-2,1), (1,1)} := by
  suffices active a = rim.filter (fun s => |axis 2 s| ≠ 2) by
    rw [this]
    decide
  apply filter_congr
  intro t _
  refine ⟨fun h he => h.2 2 he h2, fun h => ⟨⟨0,1,by decide,h0,h1⟩, ?_⟩⟩
  intro j hj
  fin_cases j
  · exact h0
  · exact h1
  · exact (h hj).elim

theorem horizontal_mass (a : Row → ℂ) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : a 2 = 0)
    (u : Point → ℂ) (hu : ∀ p ∈ triangles, relation a u p = 0) :
    patchMass inner u ≤ patchMass (active a) u := by
  let r := ‖-(a 0) / a 1‖ ^ 2
  have hr : 0 ≤ r := sq_nonneg _
  have next (x y : ℤ) (hp : (x,y) ∈ triangles) :
      ‖u (x+1,y)‖^2 = r * ‖u (x,y)‖^2 := by
    have he := hu (x,y) hp
    simp [relation, Row, Fin.sum_univ_succ, step, h2, Prod.mk_add_mk] at he
    have hx : u (x+1,y) = -(a 0) / a 1 * u (x,y) := by
      apply mul_left_cancel₀ h1
      rw [← mul_assoc, mul_div_cancel₀ _ h1]
      linear_combination he
    rw [hx, norm_mul, mul_pow]
  have bot := four_sites hr (sq_nonneg _) (next (-1) (-1) (by decide))
    (next 0 (-1) (by decide)) (next 1 (-1) (by decide))
  have mid := five_sites hr (sq_nonneg _) (next (-2) 0 (by decide))
    (next (-1) 0 (by decide)) (next 0 0 (by decide)) (next 1 0 (by decide))
  have top := four_sites hr (sq_nonneg _) (next (-2) 1 (by decide))
    (next (-1) 1 (by decide)) (next 0 1 (by decide))
  rw [active_pair a h0 h1 h2,
    show inner = {(0,-1),(1,-1),(-1,0),(1,0),(-1,1),(0,1)} by decide]
  norm_num [patchMass, Finset.sum_insert] at bot mid top ⊢
  linarith only [bot, mid, top]

theorem single_term (a : Row → ℂ) (j : Row) (hj : a j ≠ 0) (hz : ∀ i, i ≠ j → a i = 0)
    (u : Point → ℂ) (hu : ∀ p ∈ triangles, relation a u p = 0) :
    patchMass inner u = 0 := by
  have inc : ∀ i : Row, ∀ t ∈ inner, t - step i ∈ triangles := by decide
  apply sum_eq_zero
  intro t ht
  have he := hu _ (inc j t ht)
  rw [relation, sum_eq_single_of_mem j (mem_univ j) (fun i _ hi => by rw [hz i hi, zero_mul]),
    sub_add_cancel] at he
  simp [(mul_eq_zero.mp he).resolve_left hj]

end Qutrit
