module

public import Qutrit.Height
public import Qutrit.Summation

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

variable {P : Type} (p : P → Point)

def withinGrid : Prop := ∀ q, ∃ c ∈ cells, ∃ t ∈ triangles, center c + t = p q

def flag (A : Finset Point) (s : Sites p) : ℝ := if s.val ∈ A then 1 else 0

def charge (s : Sites p) : ℝ := flag p boundary s - 94/100 * flag p interior s + delta

variable [Fintype P]

def countSites (A : Finset Point) := #{s : Sites p | s.val ∈ A}

theorem flag_count (A : Finset Point) : ∑ s, flag p A s = (countSites p A : ℝ) := by
  rw [countSites, ← sum_boole]
  rfl

theorem charge_total (hn : Fintype.card (Sites p) = 1603)
    (hi : countSites p interior = 762) (hb : countSites p boundary = 714) :
    ∑ s, charge p s = -21197/10000 := by
  unfold charge
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, flag_count, flag_count,
    sum_const, nsmul_eq_mul, card_univ, hn, hi, hb]
  norm_num [delta]

theorem flag_mass (A : Finset Point) (y : Sites p → ℂ) :
    ∑ s, flag p A s * ‖y s‖^2 = patchMass A (extend p y) := by
  classical
  let B := univ.filter (fun s : Sites p => s.val ∈ A)
  let f : Sites p → Point := Subtype.val
  have h : B.image f ⊆ A := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hs).2
  have he : (∑ t ∈ B.image f, ‖extend p y t‖^2) = patchMass A (extend p y) := by
    apply sum_subset h
    intro t ha ht
    have hn : t ∉ Sites p := by
      intro hm
      exact ht (mem_image.mpr ⟨⟨t,hm⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩)
    simp [extend, hn]
  rw [← he, sum_image (show Function.Injective f from Subtype.val_injective).injOn]
  have he' (s : Sites p) : extend p y (f s) = y s := extend_at p y s
  simp only [B, sum_filter, flag, ite_mul, one_mul, zero_mul, he']

theorem charge_energy (y : Sites p → ℂ) :
    ∑ s, charge p s * ‖y s‖^2 =
    patchMass boundary (extend p y) - 94/100 * patchMass interior (extend p y) +
    delta * energy y := by
  simp only [charge, add_mul, sub_mul, mul_assoc, sum_add_distrib, sum_sub_distrib,
    ← Finset.mul_sum, flag_mass, energy]

variable [DecidableEq P]
def detector := witness (group p) (amp p height T0) (charge p) penalty

theorem margin (hex : ExactCell) (hp : covers p) (hi : Function.Injective p) (hg : withinGrid p)
    (x : Coord P → ℂ) (hr : (rows x).rank ≤ 2) :
    energy x / (60000 * maxWeight) ≤ quad (detector p) x := by
  have ha := amp_pos p height T0 T_pos
  have ho : Function.Surjective (group p) := Set.rangeFactorization_surjective
  apply numerical_margin (Y := size (coeff p x)) (E := size (errorVec p x)) maxWeight_ge
  · rw [size_sq, size_sq]
    exact norm_bound _ _ x ho ha (mass_bound p hi hg)
  · rw [size_sq, size_sq, detector, witness_energy _ _ x ho ha, charge_energy]
    exact add_le_add_left (add_le_add_left (global_estimate p x hex hp hr) _) _

theorem two_block_positive (hex : ExactCell) (hp : covers p) (hi : Function.Injective p)
    (hg : withinGrid p) (x : Coord P → ℂ) (hr : (rows x).rank ≤ 2) :
    0 ≤ quad (detector p) x :=
  (div_nonneg (energy_nonneg x) (mul_nonneg (by norm_num)
    (zero_le_one.trans maxWeight_ge))).trans (margin p hex hp hi hg x hr)

end Qutrit
