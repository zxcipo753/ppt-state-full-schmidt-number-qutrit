module

public import Qutrit.Results

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

variable {P : Type} (p : P → Point)

def intAmp (i : Coord P) : ℕ := (10^26)^height (site p i)

theorem amp_integer (i : Coord P) : amp p height T0 i = ↑(intAmp p i) := by
  simp only [amp, T0, intAmp, Nat.cast_pow, Nat.cast_ofNat]

variable [Fintype P]

def intMass (s : Sites p) : ℕ := ∑ i with group p i = s, (intAmp p i)^2

theorem mass_integer (s : Sites p) :
    mass (group p) (amp p height T0) s = ↑(intMass p s) := by
  simp only [mass, amp_integer, intMass, Nat.cast_sum, Nat.cast_pow]

theorem lattice_integral (i j : Coord P) :
    ∃ n : ℕ, lattice p height T0 i j = (n : ℂ) := by
  rw [lattice, state_entry, amp_integer, amp_integer]
  split
  · exact ⟨intAmp p i * intAmp p j, by simp⟩
  · exact ⟨0, by simp⟩

omit [Fintype P] in
theorem flag_rational (A : Finset Point) (s : Sites p) : ∃ q : ℚ, flag p A s = (q : ℝ) := by
  unfold flag
  split
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

omit [Fintype P] in
theorem charge_rational (s : Sites p) : ∃ q : ℚ, charge p s = (q : ℝ) := by
  obtain ⟨u,hu⟩ := flag_rational p boundary s
  obtain ⟨v,hv⟩ := flag_rational p interior s
  exact ⟨u - 94/100*v + 1/10000, by rw [charge,hu,hv,delta]; push_cast; rfl⟩

theorem detector_rational [DecidableEq P] (i j : Coord P) :
    ∃ q : ℚ, detector p i j = (q : ℂ) := by
  obtain ⟨v,hv⟩ := charge_rational p (group p i)
  refine ⟨(if i = j then 10^15 else 0) +
    if group p i = group p j then (intAmp p i : ℚ) * intAmp p j *
      (v / (intMass p (group p i) : ℚ)^2 - 10^15 / (intMass p (group p i) : ℚ))
    else 0, ?_⟩
  rw [detector, witness_entry, amp_integer, amp_integer, hv, mass_integer, penalty]
  split_ifs <;> push_cast <;> rfl

theorem density_rational (i j : Coord P) :
    ∃ q : ℚ, density (group p) (amp p height T0) i j = (q : ℂ) := by
  obtain ⟨n,h⟩ := lattice_integral p i j
  refine ⟨(↑(∑ s, intMass p s) : ℚ)⁻¹ * n, ?_⟩
  unfold lattice at h
  rw [density, Matrix.smul_apply, h, Complex.real_smul]
  simp [total, mass_integer]

theorem detector_symmetric [DecidableEq P] : (detector p)ᵀ = detector p := by
  have hh : (detector p)ᴴ = detector p := witness_hermitian _ _ _ _
  ext i j
  have he := congrArg (fun A => A i j) hh
  change star (detector p j i) = detector p i j at he
  rw [transpose_apply, ← he]
  obtain ⟨q,hq⟩ := detector_rational p j i
  rw [hq, star_ratCast]

end Qutrit
