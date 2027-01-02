module

public import Qutrit.Incidence

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

variable {I S : Type} [Fintype I] [Fintype S] [DecidableEq S]
  (g : I → S) (a : I → ℝ) (w : S → ℝ) (μ : ℝ)

def weights : Matrix S S ℂ := diagonal fun s => (w s : ℂ)

omit [Fintype S] in
theorem weights_hermitian : (weights w).IsHermitian := by
  apply isHermitian_diagonal_of_self_adjoint
  ext s
  simp [Pi.star_apply]

variable [DecidableEq I]

def residual : Matrix I I ℂ := 1 - incidence g a * dual g a

def witness : Matrix I I ℂ :=
  (dual g a)ᴴ * weights w * dual g a + μ • residual g a

theorem residual_hermitian : (residual g a).IsHermitian :=
  isHermitian_one.sub (dual_projection g a).symm

theorem witness_hermitian : (witness g a w μ).IsHermitian := by
  apply IsHermitian.add _ ((residual_hermitian g a).smul (show IsSelfAdjoint μ from rfl))
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (weights_hermitian w).eq, Matrix.mul_assoc]

theorem residual_kills (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) :
    residual g a * incidence g a = 0 := by
  rw [residual, Matrix.sub_mul, Matrix.mul_assoc, dual_left g a onto ha, Matrix.one_mul,
    Matrix.mul_one, sub_self]

theorem residual_square (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) :
    (residual g a)ᴴ * residual g a = residual g a := by
  rw [(residual_hermitian g a).eq]
  conv_lhs => rhs; unfold residual
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, residual_kills g a onto ha,
    Matrix.zero_mul, sub_zero]

theorem witness_on_sites (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) :
    witness g a w μ * incidence g a = (dual g a)ᴴ * weights w := by
  rw [witness, Matrix.add_mul, Matrix.mul_assoc, dual_left g a onto ha, Matrix.mul_one,
    Matrix.smul_mul, residual_kills g a onto ha, smul_zero, add_zero]

theorem compression (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) :
    (incidence g a)ᴴ * witness g a w μ * incidence g a = weights w := by
  rw [Matrix.mul_assoc, witness_on_sites g a w μ onto ha, ← Matrix.mul_assoc,
    ← conjTranspose_mul, dual_left g a onto ha, conjTranspose_one, Matrix.one_mul]

theorem pairing (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) :
    (witness g a w μ * stateOp g a).trace = ↑(∑ s, w s) := by
  rw [stateOp, ← Matrix.mul_assoc, trace_mul_cycle, compression g a w μ onto ha,
    weights, trace_diagonal, Complex.ofReal_sum]

omit [DecidableEq I] in
theorem dual_entry (s : S) (i : I) :
    dual g a s i = if g i = s then (a i : ℂ) / mass g a s else 0 := by
  rw [dual, diagonal_mul, conjTranspose_apply]
  by_cases h : g i = s <;> simp [incidence, h, div_eq_mul_inv, mul_comm]

theorem eigen_sites (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) :
    witness g a w μ * incidence g a =
      incidence g a * weights (fun s => w s / mass g a s) := by
  rw [witness_on_sites g a w μ onto ha]
  ext i s
  rw [weights, weights, mul_diagonal, mul_diagonal, conjTranspose_apply, dual_entry]
  by_cases h : g i = s <;> simp [incidence, h]
  ring

theorem eigen_complement (x : I → ℂ) (hx : (incidence g a)ᴴ *ᵥ x = 0) :
    witness g a w μ *ᵥ x = μ • x := by
  have hd : dual g a *ᵥ x = 0 := by rw [dual, ← mulVec_mulVec, hx, mulVec_zero]
  rw [witness, add_mulVec, ← mulVec_mulVec, hd, mulVec_zero, smul_mulVec, residual,
    sub_mulVec, one_mulVec, ← mulVec_mulVec, hd, mulVec_zero, sub_zero, zero_add]

omit [DecidableEq I] in
theorem projector_entry (i j : I) :
    (incidence g a * dual g a) i j =
    if g i = g j then (a i : ℂ) * a j / mass g a (g i) else 0 := by
  simp only [mul_apply, dual_entry, incidence, of_apply, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  by_cases h : g i = g j
  · simp [h, mul_div_assoc]
  · simp [h, Ne.symm h]

theorem witness_entry (i j : I) :
    witness g a w μ i j = (if i = j then (μ : ℂ) else 0) +
      if g i = g j then (a i : ℂ) * a j *
        (w (g i) / (mass g a (g i) : ℂ)^2 - μ / (mass g a (g i) : ℂ)) else 0 := by
  rw [witness, Matrix.add_apply, Matrix.smul_apply, residual, Matrix.sub_apply,
    projector_entry, one_apply, Complex.real_smul, mul_apply]
  rw [sum_eq_single (g i)]
  · simp only [weights, mul_diagonal, conjTranspose_apply, dual_entry]
    by_cases h : g i = g j
    · simp only [h, ite_true, Complex.star_def, map_div₀, Complex.conj_ofReal]
      split <;> ring
    · have e : i ≠ j := fun E => h (congrArg g E)
      simp [h, Ne.symm h, e]
  · intro s _ hs
    simp [weights, mul_diagonal, dual_entry, Ne.symm hs]
  · simp

theorem block_coefficient (d t v : ℝ) (hd : 0 < d) (ht : 0 < t) :
    t * (v / (d*t)^2 - μ / (d*t)) = v / (d^2*t) - μ / d ∧
    μ + d * (v / (d^2*t) - μ / d) = v / (d*t) ∧
    t * (d * μ + d^2 * (v / (d^2*t) - μ / d)) = v := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end Qutrit
