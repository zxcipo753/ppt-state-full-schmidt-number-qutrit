module

public import Qutrit.Margin

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

variable {I S : Type} [Fintype I] [Fintype S]

theorem positive_trace_gram (A : Matrix I I ℂ) (ha : A.PosSemidef) (B : Matrix I S ℂ) :
    0 ≤ (A * (B * Bᴴ)).trace.re := by
  rw [← Matrix.mul_assoc, trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (ha.conjTranspose_mul_mul_same B).trace_nonneg).1

theorem positive_trace_core [DecidableEq I] (A : Matrix I I ℂ) (ha : A.PosSemidef)
    (z : I → Point) : 0 ≤ (A * core T0 z).trace.re := by
  rw [core, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    trace_add, trace_smul, trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact add_nonneg
    (mul_nonneg (sub_pos.mpr (inv_lt_one_of_one_lt₀ T_gt)).le
      (Complex.nonneg_iff.mp ha.trace_nonneg).1)
    (mul_nonneg (inv_pos.mpr T_pos).le (positive_trace_gram A ha _))

variable {P : Type} [Fintype P] (p : P → Point)

def parity (i : Coord P) : Bool := decide (height (site p i) % 2 = 1)

def binaryGaps : Prop := ∀ i j, base p i = base p j →
  let x := height (site p i) + height (site p j)
  let y := 2 * height (base p i + step i.1 + step j.1)
  x = y ∨ x = y + 1

omit [Fintype P] in
theorem parity_gap (hg : binaryGaps p) : gapLaw p height (parity p) := by
  intro i j hij
  have h := hg i j hij
  dsimp only at h
  simp only [parity, decide_eq_decide]
  split <;> omega

theorem positive_gamma_pairing (hg : binaryGaps p)
    (A : Matrix (Coord P) (Coord P) ℂ) (ha : A.PosSemidef) :
    0 ≤ (gamma A * lattice p height T0).trace.re := by
  rw [gamma_pairing, gamma_factor p height T0 (parity p) T_gt (parity_gap p hg),
    ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc]
  exact positive_trace_core _ (ha.conjTranspose_mul_mul_same _) _

variable [DecidableEq P]

theorem detector_trace (hn : Fintype.card (Sites p) = 1603)
    (hi : countSites p interior = 762) (hb : countSites p boundary = 714) :
    (detector p * lattice p height T0).trace = ↑((-21197/10000 : ℝ)) := by
  rw [detector, lattice, pairing (group p) _ _ _ Set.rangeFactorization_surjective
    (amp_pos p height T0 T_pos), charge_total p hn hi hb]

theorem no_decomposition (hg : binaryGaps p) (hn : Fintype.card (Sites p) = 1603)
    (hi : countSites p interior = 762) (hb : countSites p boundary = 714) :
    ¬ ∃ A B : Matrix (Coord P) (Coord P) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ detector p = A + gamma B := by
  rintro ⟨A,B,ha,hb',he⟩
  have h := congrArg Complex.re (detector_trace p hn hi hb)
  rw [he, Matrix.add_mul, trace_add, Complex.add_re, Complex.ofReal_re] at h
  have hx : 0 ≤ (A * lattice p height T0).trace.re := positive_trace_gram A ha (V p)
  linarith [positive_gamma_pairing p hg B hb']

end Qutrit
