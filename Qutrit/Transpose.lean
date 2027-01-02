module

public import Qutrit.Incidence
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

abbrev Point := ℤ × ℤ
abbrev Row := Fin 3
abbrev Coord (P : Type) := Row × P

def step : Row → Point := ![(0,0), (1,0), (0,1)]

variable {P : Type}

/-- Transpose the qutrit indices. -/
def gamma (A : Matrix (Coord P) (Coord P) ℂ) : Matrix (Coord P) (Coord P) ℂ :=
  of fun i j => A (j.1, i.2) (i.1, j.2)

theorem gamma_twice (A : Matrix (Coord P) (Coord P) ℂ) : gamma (gamma A) = A := rfl

theorem gamma_trace [Fintype P] (A : Matrix (Coord P) (Coord P) ℂ) :
    (gamma A).trace = A.trace := rfl

theorem gamma_smul (c : ℝ) (A : Matrix (Coord P) (Coord P) ℂ) :
    gamma (c • A) = c • gamma A := rfl

theorem gamma_adjoint (A : Matrix (Coord P) (Coord P) ℂ) : gamma Aᴴ = (gamma A)ᴴ := rfl

theorem gamma_pairing [Fintype P] (A B : Matrix (Coord P) (Coord P) ℂ) :
    (gamma A * B).trace = (A * gamma B).trace := by
  simp only [Matrix.trace, diag_apply, mul_apply, Fintype.sum_prod_type, gamma, of_apply]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

variable (p : P → Point) (F : Point → ℕ) (T : ℝ)

def site (i : Coord P) := p i.2 + step i.1
def base (i : Coord P) := p i.2 - step i.1
abbrev Sites := Set.range (site p)
def group := Set.rangeFactorization (site p)
def amp (i : Coord P) := T ^ F (site p i)

theorem amp_pos (hT : 0 < T) (i : Coord P) : 0 < amp p F T i := pow_pos hT _

theorem same_base (i j : Coord P) :
    group p (j.1,i.2) = group p (i.1,j.2) ↔ base p i = base p j := by
  rw [Subtype.ext_iff]
  change p i.2 + step j.1 = p j.2 + step i.1 ↔ p i.2 - step i.1 = p j.2 - step j.1
  constructor <;> intro h <;> apply sub_eq_zero.mp <;>
    convert sub_eq_zero.mpr h using 1 <;> abel

variable [Fintype P]

def lattice := stateOp (group p) (amp p F T)

theorem gamma_entry (i j : Coord P) :
    gamma (lattice p F T) i j = if base p i = base p j then
      (T : ℂ) ^ (2 * F (base p i + step i.1 + step j.1)) else 0 := by
  simp only [gamma, of_apply, lattice, state_entry, same_base]
  split
  · rename_i h
    have e : p j.2 + step i.1 = p i.2 + step j.1 :=
      congrArg Subtype.val ((same_base p i j).mpr h).symm
    simp only [amp, site, base, sub_add_cancel, e, Complex.ofReal_pow, two_mul, pow_add]
  · rfl

/-- The bit records the two classes in the 0,1,1 gap pattern.
    Constant bits cover the other three block types. -/
def gapLaw (b : Coord P → Bool) : Prop :=
  ∀ i j, base p i = base p j →
    F (site p i) + F (site p j) = 2 * F (base p i + step i.1 + step j.1) +
      (if b i = b j then 0 else 1)

def label (b : Coord P → Bool) (i : Coord P) := (base p i, b i)

abbrev Classes (b : Coord P → Bool) := Set.range (label p b)

section Core
variable {K : Type} [Fintype K] [DecidableEq K] (z : K → Point)

def core : Matrix K K ℂ :=
  (1 - T⁻¹) • (1 : Matrix K K ℂ) + T⁻¹ • stateOp (Set.rangeFactorization z) (fun _ => 1)

theorem core_definite (hT : 1 < T) : (core T z).PosDef := by
  have ht : 0 < T := by linarith
  exact (PosDef.one.smul (sub_pos.mpr (inv_lt_one_of_one_lt₀ hT))).add_posSemidef
    ((state_psd _ _).smul (inv_pos.mpr ht).le)

theorem core_entry (i j : K) : core T z i j =
    if z i = z j then (if i = j then 1 else (T : ℂ)⁻¹) else 0 := by
  simp only [core, Matrix.add_apply, Matrix.smul_apply, state_entry, Subtype.ext_iff, one_apply]
  by_cases e : i = j
  · subst j
    simp [Complex.real_smul]
  · by_cases h : z i = z j <;> simp [e, Set.rangeFactorization, h, Complex.real_smul]
end Core

variable (b : Coord P → Bool)

def blockLift := incidence (Set.rangeFactorization (label p b)) (amp p F T)
def blockCore := core T (fun x : Classes p b => x.val.1)

theorem gamma_factor (hT : 1 < T) (hg : gapLaw p F b) :
    gamma (lattice p F T) =
      blockLift p F T b * blockCore p T b * (blockLift p F T b)ᴴ := by
  ext i j
  rw [gamma_entry, blockLift, weighted_entry, blockCore, core_entry]
  simp only [Subtype.ext_iff, Set.rangeFactorization, label, Prod.mk.injEq, amp, Complex.ofReal_pow]
  by_cases h : base p i = base p j
  · simp only [h, ite_true, true_and]
    have he := hg i j h
    rw [h] at he
    by_cases e : b i = b j
    · simp only [e, ite_true, add_zero] at he ⊢
      rw [mul_one, ← pow_add, he]
    · have ht : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      simp only [e, ite_false] at he ⊢
      rw [mul_right_comm, ← pow_add, he, pow_succ, mul_inv_cancel_right₀ ht]
  · simp [h]

theorem lattice_ppt (hT : 1 < T) (hg : gapLaw p F b) :
    (gamma (lattice p F T)).PosSemidef := by
  rw [gamma_factor p F T b hT hg]
  exact (core_definite T _ hT).posSemidef.mul_mul_conjTranspose_same _

theorem gamma_rank (hT : 1 < T) (hg : gapLaw p F b) :
    (gamma (lattice p F T)).rank = Fintype.card (Classes p b) := by
  rw [gamma_factor p F T b hT hg]
  have hA : (blockLift p F T b).rank = Fintype.card (Classes p b) :=
    rank_incidence _ _ Set.rangeFactorization_surjective (amp_pos p F T (by linarith))
  have hC : (blockCore p T b).rank = Fintype.card (Classes p b) :=
    rank_of_isUnit _ (core_definite T _ hT).isUnit
  have hB := rank_conjTranspose (blockLift p F T b)
  have lo := rank_mul_ge (blockLift p F T b) (blockCore p T b)
  have lo' := rank_mul_ge (blockLift p F T b * blockCore p T b) (blockLift p F T b)ᴴ
  have hi := rank_mul_le_right (blockLift p F T b * blockCore p T b) (blockLift p F T b)ᴴ
  unfold Classes at *
  omega

end Qutrit
