module

public import Qutrit.Geometry

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def signedContact (c d u v : Point) : Prop :=
  ∃ (j : Row) (l : ℤ), axis j u = 2 ∧ axis j v = -2 ∧
    ∀ i : Row, slope d i - slope c i = l + if i = j then 1 else 0

theorem signed_forward (c d u v : Point) (hu : u ∈ cell) (hv : v ∈ cell)
    (e : center c + u = center d + v)
    (off : d - c = (-1,0) ∨ d - c = (0,1) ∨ d - c = (1,-1)) :
    signedContact c d u v := by
  simp only [cell, ball, mem_filter, mem_product, mem_Icc, abs_le] at hu hv
  simp only [Prod.ext_iff, center, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at e off
  rcases off with h | h | h
  · refine ⟨0, -1, ?_, ?_, ?_⟩
    · simp [axis]; omega
    · simp [axis]; omega
    · intro i; fin_cases i <;> simp [slope] <;> omega
  · refine ⟨1, 0, ?_, ?_, ?_⟩
    · simp [axis]; omega
    · simp [axis]; omega
    · intro i; fin_cases i <;> simp [slope] <;> omega
  · refine ⟨2, 0, ?_, ?_, ?_⟩
    · simp [axis]; omega
    · simp [axis]; omega
    · intro i; fin_cases i <;> simp [slope] <;> omega

theorem signed_shared_side (c d u v : Point) (hu : u ∈ cell) (hv : v ∈ cell)
    (e : center c + u = center d + v) (ne : c ≠ d) :
    signedContact c d u v ∨ signedContact d c v u := by
  rcases neighbor_offsets c d u v hu hv e ne with h | h | h | h
  · exact Or.inl (signed_forward c d u v hu hv e (Or.inl h))
  · exact Or.inl (signed_forward c d u v hu hv e (Or.inr (Or.inl h)))
  · exact Or.inl (signed_forward c d u v hu hv e (Or.inr (Or.inr h)))
  · exact Or.inr (signed_forward d c v u hv hu e.symm h)

end Qutrit
