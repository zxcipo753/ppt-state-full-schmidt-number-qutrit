module

public import Qutrit.Witness
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

variable {I S : Type} [Fintype I] [Fintype S]

def energy (x : I → ℂ) : ℝ := ∑ i, ‖x i‖^2

def quad (A : Matrix I I ℂ) (x : I → ℂ) := (star x ⬝ᵥ (A *ᵥ x)).re

theorem energy_nonneg (x : I → ℂ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem quad_add (A B : Matrix I I ℂ) (x : I → ℂ) :
    quad (A+B) x = quad A x + quad B x := by
  rw [quad, add_mulVec, dotProduct_add, Complex.add_re]
  rfl

theorem quad_scale (A : Matrix I I ℂ) (x : I → ℂ) (k : ℝ) :
    quad (k • A) x = k * quad A x := by
  rw [quad, smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rfl

theorem norm_term (z : ℂ) : star z * z = ↑(‖z‖^2) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem quad_pull (A : Matrix I S ℂ) (B : Matrix I I ℂ) (x : S → ℂ) :
    quad (Aᴴ * B * A) x = quad B (A *ᵥ x) := by
  simp only [quad, ← mulVec_mulVec, star_mulVec]
  rw [dotProduct_mulVec]

theorem quad_gram (A : Matrix I S ℂ) (x : S → ℂ) :
    quad (Aᴴ * A) x = energy (A *ᵥ x) := by
  unfold quad
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp only [dotProduct, Pi.star_apply, norm_term, Complex.re_sum, Complex.ofReal_re, energy]

variable [DecidableEq S]

theorem quad_weights (w : S → ℝ) (x : S → ℂ) :
    quad (weights w) x = ∑ i, w i * ‖x i‖^2 := by
  simp only [quad, dotProduct, weights, mulVec_diagonal, Complex.re_sum, Pi.star_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm, norm_term, Complex.re_ofReal_mul, Complex.ofReal_re]

theorem quad_identity (x : S → ℂ) : quad 1 x = energy x := by
  simpa using quad_gram (1 : Matrix S S ℂ) x

variable [DecidableEq I] (g : I → S) (a : I → ℝ) (x : I → ℂ)

theorem residual_energy (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) :
    quad (residual g a) x = energy (residual g a *ᵥ x) := by
  rw [← quad_gram, residual_square g a onto ha]

theorem witness_energy (onto : Function.Surjective g) (ha : ∀ i, 0 < a i)
    (w : S → ℝ) (μ : ℝ) :
    quad (witness g a w μ) x =
      (∑ s, w s * ‖(dual g a *ᵥ x) s‖^2) + μ * energy (residual g a *ᵥ x) := by
  rw [witness, quad_add, quad_pull, quad_weights, quad_scale, residual_energy g a x onto ha]

theorem orthogonal_energy (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) :
    energy x = (∑ s, mass g a s * ‖(dual g a *ᵥ x) s‖^2) +
      energy (residual g a *ᵥ x) := by
  have decomp : (dual g a)ᴴ * weights (mass g a) * dual g a + residual g a = 1 := by
    rw [weights, ← gram_sites, ← Matrix.mul_assoc, ← conjTranspose_mul,
      ← dual_projection, Matrix.mul_assoc (incidence g a) (dual g a) (incidence g a),
      dual_left g a onto ha, Matrix.mul_one, residual, add_sub_cancel]
  rw [← quad_weights, ← quad_pull, ← residual_energy g a x onto ha, ← quad_add,
    decomp, quad_identity]

theorem norm_bound (onto : Function.Surjective g) (ha : ∀ i, 0 < a i)
    {B : ℝ} (hB : ∀ s, mass g a s ≤ B) :
    energy x ≤ B * energy (dual g a *ᵥ x) + energy (residual g a *ᵥ x) := by
  rw [orthogonal_energy g a x onto ha]
  unfold energy
  rw [mul_sum]
  exact add_le_add_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hB i) (sq_nonneg _)) _

def size {K : Type} [Fintype K] (u : K → ℂ) : ℝ := √(energy u)

theorem size_sq {K : Type} [Fintype K] (u : K → ℂ) :
    size u ^ 2 = energy u := Real.sq_sqrt (energy_nonneg u)

theorem size_nonneg {K : Type} [Fintype K] (u : K → ℂ) :
    0 ≤ size u := Real.sqrt_nonneg _

theorem coord_bound {K : Type} [Fintype K] (u : K → ℂ) (i : K) :
    ‖u i‖ ≤ size u := by
  have h : ‖u i‖^2 ≤ energy u :=
    single_le_sum (f := fun j => ‖u j‖^2) (fun j _ => sq_nonneg _) (mem_univ i)
  nlinarith [size_sq u, size_nonneg u]

end Qutrit
