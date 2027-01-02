module

public import Qutrit.Hexagon
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def cells := ball 6
def center (c : Point) : Point := (2*c.1+4*c.2, 2*c.1-2*c.2)
def translate (c : Point) (A : Finset Point) := A.image (center c + ·)
def columns := cells.biUnion fun c => translate c triangles
def interior := cells.biUnion fun c => translate c inner
def boundary := cells.biUnion fun c => translate c rim

def slope (c : Point) : Row → ℤ := ![0, c.1 + c.2, c.1]
def plane (c s : Point) : ℤ :=
  (c.1+c.2)*s.1 + c.1*s.2 - 2*(c.1^2 + c.1*c.2 + c.2^2)
def height (s : Point) : ℕ := cells.sup (fun c => (plane c s).toNat)

set_option maxRecDepth 200000 in
theorem center_count : #cells = 127 := by decide

theorem plane_change (c d t : Point) :
    plane d (center c + t) - plane c (center c + t) = plane (d-c) t := by
  simp [plane, center]
  ring

theorem plane_max (c t : Point) (ht : t ∈ cell) : plane c t ≤ 0 := by
  obtain ⟨a,b⟩ := c
  obtain ⟨x,y⟩ := t
  simp only [cell, ball, mem_filter, mem_product, mem_Icc, abs_le] at ht
  change (a+b)*x + a*y - 2*(a^2+a*b+b^2) ≤ 0
  by_contra! h
  have hx : x^2 ≤ 4 := by nlinarith
  have hy : y^2 ≤ 4 := by nlinarith
  have hq : (a+b)^2+a^2+2*b^2 < 8 := by
    nlinarith [sq_nonneg (a+b-x), sq_nonneg (a-y)]
  have ha : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith [sq_nonneg (a+b), sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg (a+b), sq_nonneg a]
  obtain ⟨al,ar⟩ := ha
  obtain ⟨bl,br⟩ := hb
  interval_cases a <;> interval_cases b <;> omega

theorem cell_height (c t : Point) (hc : c ∈ cells) (ht : t ∈ cell) :
    (height (center c + t) : ℤ) = plane c (center c + t) := by
  have hm (d : Point) : plane d (center c + t) ≤ plane c (center c + t) :=
    sub_nonpos.mp ((plane_change c d t).trans_le (plane_max _ t ht))
  have h0 := hm (0,0)
  rw [show plane (0,0) (center c + t) = 0 by simp [plane]] at h0
  have he : height (center c + t) = (plane c (center c + t)).toNat :=
    le_antisymm (Finset.sup_le fun d _ => Int.toNat_le_toNat (hm d)) (Finset.le_sup (f := fun d =>
      (plane d (center c + t)).toNat) hc)
  rw [he, Int.toNat_of_nonneg h0]

theorem triangle_height (c t : Point) (hc : c ∈ cells) (ht : t ∈ triangles) (i : Row) :
    (height (center c + t + step i) : ℤ) = plane c (center c + t) + slope c i := by
  rw [add_assoc, cell_height c _ hc (vertex_mem ht i)]
  fin_cases i <;> simp [plane, step, slope] <;> ring

def contact (c d u : Point) : Prop :=
  ∃ j : Row, |axis j u| = 2 ∧
    ∀ i : Row, i ≠ j → slope d j + slope c i = slope c j + slope d i + 1

theorem neighbor_offsets (c d u v : Point) (hu : u ∈ cell) (hv : v ∈ cell)
    (e : center c + u = center d + v) (ne : c ≠ d) :
    d - c = (-1,0) ∨ d - c = (0,1) ∨ d - c = (1,-1) ∨
    c - d = (-1,0) ∨ c - d = (0,1) ∨ c - d = (1,-1) := by
  simp only [cell, ball, mem_filter, mem_product, mem_Icc, abs_le] at hu hv
  simp only [ne_eq, Prod.ext_iff, center, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
  omega

theorem forward_contact (c d u v : Point) (hu : u ∈ cell) (hv : v ∈ cell)
    (e : center c + u = center d + v)
    (off : d - c = (-1,0) ∨ d - c = (0,1) ∨ d - c = (1,-1)) : contact c d u := by
  simp only [cell, ball, mem_filter, mem_product, mem_Icc, abs_le] at hu hv
  simp only [Prod.ext_iff, center, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at e off
  rcases off with h | h | h
  · refine ⟨0, ?_, ?_⟩
    · simp [axis, abs_eq (by norm_num : (0:ℤ) ≤ 2)]; omega
    · intro i hi
      fin_cases i <;> simp [slope] at * <;> omega
  · refine ⟨1, ?_, ?_⟩
    · simp [axis, abs_eq (by norm_num : (0:ℤ) ≤ 2)]; omega
    · intro i hi
      fin_cases i <;> simp [slope] at * <;> omega
  · refine ⟨2, ?_, ?_⟩
    · simp [axis, abs_eq (by norm_num : (0:ℤ) ≤ 2)]; omega
    · intro i hi
      fin_cases i <;> simp [slope] at * <;> omega

theorem shared_side (c d u v : Point) (hu : u ∈ cell) (hv : v ∈ cell)
    (e : center c + u = center d + v) (ne : c ≠ d) :
    contact c d u ∨ contact d c v := by
  have h := neighbor_offsets c d u v hu hv e ne
  rcases h with h | h | h | h
  · exact Or.inl (forward_contact c d u v hu hv e (Or.inl h))
  · exact Or.inl (forward_contact c d u v hu hv e (Or.inr (Or.inl h)))
  · exact Or.inl (forward_contact c d u v hu hv e (Or.inr (Or.inr h)))
  · exact Or.inr (forward_contact d c v u hv hu e.symm h)

end Qutrit
