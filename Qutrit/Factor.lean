module

public import Qutrit.Schmidt
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
noncomputable section
namespace Qutrit
open Matrix Finset Unitary
open scoped ComplexOrder

theorem factor_psd {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}
    (h : M.PosSemidef) : ∃ A : Matrix I I ℂ, A * Aᴴ = M := by
  let U : Matrix I I ℂ := h.1.eigenvectorUnitary
  let d (i : I) : ℂ := ↑(Real.sqrt (h.1.eigenvalues i))
  have hd : diagonal d * (diagonal d)ᴴ = diagonal (fun i => (h.1.eigenvalues i : ℂ)) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [d, ← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  refine ⟨U * diagonal d, ?_⟩
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U _ _, hd]
  exact h.1.spectral_theorem.symm

theorem bound_all_states {P : Type} [Fintype P] (M : Matrix (Coord P) (Coord P) ℂ)
    (h : pptState M) : ensemble M 3 := by
  classical
  obtain ⟨A,rfl⟩ := factor_psd h.1
  exact ensemble_gram A

end Qutrit
