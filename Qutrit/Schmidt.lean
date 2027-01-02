module

public import Qutrit.Transpose
public import Qutrit.Energy

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

variable {P S : Type} [Fintype P] [Fintype S]

def rows (x : Coord P → ℂ) : Matrix Row P ℂ := of fun i p => x (i,p)

/-- The columns of A are the unnormalised pure vectors of a finite ensemble. -/
def ensemble (R : Matrix (Coord P) (Coord P) ℂ) (k : ℕ) : Prop :=
  ∃ n : ℕ, ∃ A : Matrix (Coord P) (Fin n) ℂ,
    A * Aᴴ = R ∧ ∀ l, (rows (A.col l)).rank ≤ k

def full (R : Matrix (Coord P) (Coord P) ℂ) : Prop :=
  ensemble R 3 ∧ ¬ ensemble R 2

def pptState (R : Matrix (Coord P) (Coord P) ℂ) : Prop :=
  R.PosSemidef ∧ (gamma R).PosSemidef ∧ R.trace = 1

theorem rank_three_bound (x : Coord P → ℂ) : (rows x).rank ≤ 3 := by
  simpa [Row] using (rows x).rank_le_card_height

theorem full_minimal {R : Matrix (Coord P) (Coord P) ℂ} (h : full R)
    {k : ℕ} (e : ensemble R k) : 3 ≤ k := by
  by_contra! hk
  obtain ⟨n, A, e, he⟩ := e
  exact h.2 ⟨n, A, e, fun l => (he l).trans (by omega)⟩

theorem ensemble_gram (A : Matrix (Coord P) S ℂ) : ensemble (A * Aᴴ) 3 := by
  let e := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, A.submatrix id e, ?_, fun _ => rank_three_bound _⟩
  exact submatrix_mul_equiv A Aᴴ id e id

theorem scaled_ensemble (A : Matrix (Coord P) S ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ensemble (c • (A * Aᴴ)) 3 := by
  have h := ensemble_gram (√c • A)
  rwa [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt hc] at h

theorem gram_pairing (W : Matrix (Coord P) (Coord P) ℂ) (A : Matrix (Coord P) S ℂ) :
    (W * (A * Aᴴ)).trace.re = ∑ s, quad W (A.col s) := by
  rw [← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_assoc, Matrix.trace, Complex.re_sum]
  apply sum_congr rfl
  intro s _
  simp only [diag_apply, mul_apply, conjTranspose_apply, quad, dotProduct, Pi.star_apply,
    mulVec, col, transpose_apply]

theorem separation (W R : Matrix (Coord P) (Coord P) ℂ)
    (hw : ∀ x, (rows x).rank ≤ 2 → 0 ≤ quad W x)
    (h : (W * R).trace.re < 0) : ¬ ensemble R 2 := by
  rintro ⟨n, A, rfl, hr⟩
  rw [gram_pairing] at h
  exact h.not_ge (sum_nonneg fun l _ => hw _ (hr l))

theorem row_relation (x : Coord P → ℂ) (hr : (rows x).rank ≤ 2) :
    ∃ ξ : Row → ℂ, (∀ i, ‖ξ i‖ ≤ 1) ∧ (∃ j, ‖ξ j‖ = 1) ∧
      ∀ q, ∑ i, ξ i * x (i,q) = 0 := by
  have hd : ¬LinearIndependent ℂ (rows x).row := by
    intro hi
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hi] at hr
    norm_num [Row] at hr
  obtain ⟨v, hv, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hd
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i => ‖v i‖) univ_nonempty
  have h : 0 < ‖v j‖ := (norm_pos_iff.mpr hk).trans_le (hj k (mem_univ k))
  refine ⟨fun i => v i / v j, fun i => ?_, ⟨j, ?_⟩, fun q => ?_⟩
  · rw [norm_div, div_le_one h]
    exact hj _ (mem_univ _)
  · rw [norm_div, div_self h.ne']
  · have he := congrFun hv q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rows, row, of_apply, Pi.zero_apply] at he
    simp_rw [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, he, zero_mul]

variable [DecidableEq S] (g : Coord P → S) (a : Coord P → ℝ)

def total := ∑ s, mass g a s

theorem total_pos [Nonempty P] (onto : Function.Surjective g) (ha : ∀ i, 0 < a i) :
    0 < total g a := by
  have : Nonempty S := Nonempty.map g inferInstance
  exact sum_pos (fun s _ => mass_pos g a onto ha s) univ_nonempty

def density := (total g a)⁻¹ • stateOp g a

theorem normalized [Nonempty P] (onto : Function.Surjective g) (ha : ∀ i, 0 < a i)
    (hp : (gamma (stateOp g a)).PosSemidef) : pptState (density g a) := by
  have hn := total_pos g a onto ha
  refine ⟨(state_psd g a).smul (inv_pos.mpr hn).le, hp.smul (inv_pos.mpr hn).le, ?_⟩
  rw [density, trace_smul, state_trace, Complex.real_smul, Complex.ofReal_inv]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn.ne')

theorem normalized_pairing [DecidableEq P] (onto : Function.Surjective g) (ha : ∀ i, 0 < a i)
    (w : S → ℝ) (μ : ℝ) :
    (witness g a w μ * density g a).trace = ↑((∑ s, w s) / total g a) := by
  rw [density, Matrix.mul_smul, trace_smul, pairing g a w μ onto ha, Complex.real_smul,
    div_eq_inv_mul, Complex.ofReal_mul]

theorem detected_full [Nonempty P] [DecidableEq P] (onto : Function.Surjective g)
    (ha : ∀ i, 0 < a i) (w : S → ℝ) (μ : ℝ) (hn : ∑ s, w s < 0)
    (hw : ∀ x, (rows x).rank ≤ 2 → 0 ≤ quad (witness g a w μ) x) :
    full (density g a) := by
  have hN := total_pos g a onto ha
  refine ⟨scaled_ensemble (incidence g a) (inv_pos.mpr hN).le, separation _ _ hw ?_⟩
  rw [normalized_pairing g a onto ha, Complex.ofReal_re]
  exact div_neg_of_neg_of_pos hn hN

end Qutrit
