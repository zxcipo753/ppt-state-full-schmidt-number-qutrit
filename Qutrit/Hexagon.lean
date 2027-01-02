module

public import Qutrit.Schmidt
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def axis (i : Row) (s : Point) : ℤ := ![-s.1-s.2, s.1, s.2] i

def ball (r : ℤ) : Finset Point :=
  ((Icc (-r) r) ×ˢ (Icc (-r) r)).filter fun s => |s.1+s.2| ≤ r

def cell := ball 2
def triangles := cell.filter fun p => ∀ i : Row, p + step i ∈ cell
def inner := ball 1 \ {(0,0)}
def rim := cell \ ball 1

set_option maxRecDepth 200000 in
theorem local_counts : #cell = 19 ∧ #triangles = 12 ∧ #inner = 6 ∧ #rim = 12 := by
  decide

set_option maxRecDepth 200000 in
theorem geometry_small : inner ⊆ cell ∧ rim ⊆ cell ∧ Disjoint inner rim := by
  decide

theorem mem_cell_iff (s : Point) :
    s ∈ cell ↔ -2 ≤ s.1 ∧ s.1 ≤ 2 ∧ -2 ≤ s.2 ∧ s.2 ≤ 2 ∧ |s.1 + s.2| ≤ 2 := by
  simp only [cell, ball, mem_filter, mem_product, mem_Icc, and_assoc]

theorem mem_triangles_iff (p : Point) :
    p ∈ triangles ↔ -2 ≤ p.1 ∧ p.1 ≤ 1 ∧ -2 ≤ p.2 ∧ p.2 ≤ 1 ∧ -2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 1 := by
  simp only [triangles, mem_filter, mem_cell_iff, abs_le]
  constructor
  · intro ⟨_, hstep⟩
    have h1 := hstep 1
    have h2 := hstep 2
    simp [step] at h1 h2
    omega
  · intro h
    refine ⟨by omega, fun i => ?_⟩
    fin_cases i <;> simp [step] <;> omega

theorem vertex_mem {p : Point} (hp : p ∈ triangles) (i : Row) : p + step i ∈ cell :=
  (mem_filter.mp hp).2 i

theorem axis_bounds {s : Point} (hs : s ∈ cell) (j : Row) :
    -2 ≤ axis j s ∧ axis j s ≤ 2 := by
  simp only [cell, ball, mem_filter, mem_product, mem_Icc, abs_le] at hs
  fin_cases j <;> simp [axis] <;> omega

theorem step_drop (p : Point) (j i : Row) (hi : i ≠ j) :
    axis j (p + step i) = axis j (p + step j) - 1 := by
  fin_cases i <;> fin_cases j <;> simp [axis, step] at * <;> omega

def active (a : Row → ℂ) : Finset Point :=
  rim.filter fun s =>
    (∃ i j : Row, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0) ∧
    ∀ j : Row, |axis j s| = 2 → a j ≠ 0

def relation (a : Row → ℂ) (u : Point → ℂ) (p : Point) := ∑ i, a i * u (p + step i)

def unitRow (a : Row → ℂ) : Prop := (∀ i, ‖a i‖ ≤ 1) ∧ ∃ j, ‖a j‖ = 1

def patchMass (A : Finset Point) (u : Point → ℂ) := ∑ s ∈ A, ‖u s‖ ^ 2

def score (a : Row → ℂ) (u : Point → ℂ) :=
  patchMass (active a) u - 94/100 * patchMass inner u

/-- The single-cell inequality, with no perturbation term. -/
def ExactCell : Prop :=
  ∀ (a : Row → ℂ) (u : Point → ℂ), unitRow a →
    (∀ p ∈ triangles, relation a u p = 0) → 0 ≤ score a u

def tailSum (a : Row → ℂ) (j : Row) (u : Point → ℂ) (p : Point) :=
  ∑ i ∈ univ.erase j, a i * u (p + step i)

theorem split_relation (a : Row → ℂ) (j : Row) (u : Point → ℂ) (p : Point) :
    relation a u p = tailSum a j u p + a j * u (p + step j) :=
  (sum_erase_add _ _ (mem_univ j)).symm

theorem tail_estimate (a : Row → ℂ) (j : Row) (u v : Point → ℂ) (p : Point)
    (ha : ∀ i, ‖a i‖ ≤ 1) {d : ℝ}
    (hv : ∀ i, i ≠ j → ‖v (p + step i) - u (p + step i)‖ ≤ d) :
    ‖tailSum a j v p - tailSum a j u p‖ ≤ 2 * d := by
  unfold tailSum
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h := sum_le_card_nsmul (univ.erase j)
    (fun i => ‖a i * v (p + step i) - a i * u (p + step i)‖) d (by
      intro i hi
      rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans (hv i (mem_erase.mp hi).1))
  simpa [card_erase_of_mem (mem_univ j), Row, two_smul, two_mul] using h

theorem repair_stage (a : Row → ℂ) (u : Point → ℂ) (j : Row) (hj : ‖a j‖ = 1)
    (ha : ∀ i, ‖a i‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ p ∈ triangles, ‖relation a u p‖ ≤ r) (n : ℕ) :
    ∃ v : Point → ℂ, (∀ s, ‖v s - u s‖ ≤ (2^n-1)*r) ∧
      ∀ p ∈ triangles, axis j (p + step j) ≤ (n : ℤ)-2 → relation a v p = 0 := by
  induction n with
  | zero =>
    refine ⟨u, by simp, fun p hp h => ?_⟩
    obtain ⟨i, hi⟩ := exists_ne j
    have he := step_drop p j i hi
    have hb := axis_bounds (vertex_mem hp i) j
    omega
  | succ n ih =>
    obtain ⟨v, hv, he⟩ := ih
    let next := fun s : Point => if s - step j ∈ triangles ∧ axis j s = (n : ℤ)-1 then
      -(tailSum a j v (s - step j)) / a j else v s
    have hj' : a j ≠ 0 := norm_ne_zero_iff.mp (by rw [hj]; norm_num)
    refine ⟨next, fun s => ?_, fun p hp h => ?_⟩
    · dsimp only [next]
      split
      · rename_i hs
        let p := s - step j
        have hpu := hu p hs.1
        rw [split_relation a j, show p + step j = s by simp [p]] at hpu
        have hb := tail_estimate a j u v p ha (fun i _ => hv _)
        rw [← one_mul ‖_ - _‖, ← hj, ← norm_mul, mul_sub, mul_div_cancel₀ _ hj']
        have ht := norm_add_le (tailSum a j v p - tailSum a j u p)
          (tailSum a j u p + a j * u s)
        rw [← add_assoc, sub_add_cancel] at ht
        rw [show -tailSum a j v (s - step j) - a j * u s =
          -(tailSum a j v p + a j * u s) by dsimp [p]; ring, norm_neg, hj, pow_succ]
        change ‖tailSum a j v p + a j * u s‖ ≤ _
        linarith
      · have hh := hv s
        rw [pow_succ]
        nlinarith [mul_nonneg (show (0:ℝ) ≤ 2^n by positivity) hr]
    · have ht : tailSum a j next p = tailSum a j v p := by
        apply sum_congr rfl
        intro i hi
        have hd := step_drop p j i (mem_erase.mp hi).1
        have hn : axis j (p + step i) ≠ (n : ℤ)-1 := by omega
        simp [next, hn]
      rw [split_relation a j, ht]
      by_cases h' : axis j (p + step j) = (n : ℤ)-1
      · simp [next, hp, h', mul_div_cancel₀ _ hj']
      · have hh := he p hp (by omega)
        rw [split_relation a j] at hh
        simpa [next, h'] using hh

end Qutrit
