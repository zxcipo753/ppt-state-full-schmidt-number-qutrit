module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

variable {I S : Type} [DecidableEq S] (g : I → S) (a : I → ℝ)

/-- A row has one nonzero entry, at the site determined by the row. -/
def incidence : Matrix I S ℂ := of fun i s => if g i = s then ↑(a i) else 0

variable [Fintype I]

def mass (s : S) : ℝ := ∑ i : I with g i = s, (a i)^2

theorem mass_pos (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) (s : S) :
    0 < mass g a s := by
  obtain ⟨i, hi⟩ := onto s
  exact sum_pos (fun j _ => pow_pos (ha j) _) ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

theorem mass_uniform (t : S → ℝ) (s : S) :
    mass g (t ∘ g) s = (#{i : I | g i = s} : ℝ) * t s ^ 2 := by
  unfold mass
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi => by rw [Function.comp_apply, (mem_filter.mp hi).2]

theorem gram_sites :
    (incidence g a)ᴴ * incidence g a = diagonal (fun s => (mass g a s : ℂ)) := by
  ext s t
  by_cases h : s = t
  · subst t
    simp only [mul_apply, conjTranspose_apply, incidence, of_apply, diagonal_apply_eq,
      mass, Complex.ofReal_sum, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : g i = s <;> simp [hi, pow_two]
  · rw [diagonal_apply_ne _ h, mul_apply]
    apply sum_eq_zero
    intro i _
    by_cases hi : g i = s <;> simp [incidence, hi, h]

variable [Fintype S]

def dual : Matrix S I ℂ :=
  diagonal (fun s => (mass g a s : ℂ)⁻¹) * (incidence g a)ᴴ

theorem dual_left (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) :
    dual g a * incidence g a = 1 := by
  rw [dual, Matrix.mul_assoc, gram_sites, diagonal_mul_diagonal]
  ext s t
  have hp : (mass g a s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos g a onto ha s).ne'
  by_cases h : s = t
  · subst t
    simp [hp]
  · simp [one_apply, h]


theorem rank_incidence (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) :
    (incidence g a).rank = Fintype.card S := by
  refine le_antisymm (rank_le_card_width _) ?_
  simpa [dual_left g a onto ha] using rank_mul_le_right (dual g a) (incidence g a)

def stateOp : Matrix I I ℂ := incidence g a * (incidence g a)ᴴ

theorem state_psd : (stateOp g a).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

theorem state_rank (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) :
    (stateOp g a).rank = Fintype.card S := by
  rw [stateOp, rank_self_mul_conjTranspose, rank_incidence g a onto ha]

omit [Fintype I] in
theorem state_entry (i j : I) :
    stateOp g a i j = if g i = g j then (a i : ℂ) * a j else 0 := by
  simp [stateOp, mul_apply, incidence, ite_mul, apply_ite, eq_comm]
  split <;> simp_all

theorem state_trace : (stateOp g a).trace = ↑(∑ s, mass g a s) := by
  rw [stateOp, trace_mul_comm, gram_sites]
  simp [Matrix.trace]

omit [Fintype I] in
theorem incidence_action (y : S → ℂ) (i : I) :
    (incidence g a *ᵥ y) i = a i * y (g i) := by
  simp [mulVec, dotProduct, incidence, ite_mul]

theorem dual_projection :
    incidence g a * dual g a = (incidence g a * dual g a)ᴴ := by
  rw [dual, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have he : (diagonal fun s => (mass g a s : ℂ)⁻¹)ᴴ =
      diagonal fun s => (mass g a s : ℂ)⁻¹ := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  rw [he, Matrix.mul_assoc]

omit [Fintype I] in
theorem weighted_entry (M : Matrix S S ℂ) (i j : I) :
    (incidence g a * M * (incidence g a)ᴴ) i j = a i * M (g i) (g j) * a j := by
  simp [mul_apply, incidence, ite_mul, apply_ite]

end Qutrit
