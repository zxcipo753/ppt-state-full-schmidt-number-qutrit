module

public import Qutrit.Restriction
public import Qutrit.Constants

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

theorem height_bound (c t : Point) (hc : c ∈ cells) (ht : t ∈ cell) :
    height (center c + t) ≤ 84 := by
  have hh := cell_height c t hc ht
  obtain ⟨a,b⟩ := c
  obtain ⟨x,y⟩ := t
  simp only [cells, cell, ball, mem_filter, mem_product, mem_Icc, abs_le] at hc ht
  obtain ⟨⟨⟨al,ar⟩,bl,br⟩,cl,cr⟩ := hc
  obtain ⟨⟨⟨xl,xr⟩,yl,yr⟩,zl,zr⟩ := ht
  have hq : a^2 + a*b + b^2 ≤ 36 := by
    have h1 : a^2 ≤ 36 := by nlinarith only [al,ar]
    have h2 : b^2 ≤ 36 := by nlinarith only [bl,br]
    have h3 : (a+b)^2 ≤ 36 := by nlinarith only [cl,cr]
    rcases le_total 0 (a*b) with h | h
    · linarith only [h3,h]
    rcases le_total 0 (a*(a+b)) with g | g
    · by_contra! he
      have ha : 0 < a*(a+b) := by linarith only [he,h2]
      have hb : 0 < b*(a+b) := by linarith only [he,h1]
      linarith only [mul_pos ha hb, mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (a+b))]
    · linarith only [h2,g]
  have hm : (a+b)*x + a*y ≤ 12 := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · linarith only [al,ar,bl,br,cl,cr,mul_le_mul_of_nonneg_left zr ha, mul_le_mul_of_nonneg_left xr hb]
    · rcases le_total 0 (a+b) with h | h
      · linarith only [al,ar,bl,br,cl,cr,mul_le_mul_of_nonneg_left zr h, mul_le_mul_of_nonpos_left yr hb]
      · linarith only [al,ar,bl,br,cl,cr,mul_le_mul_of_nonpos_left xl h, mul_le_mul_of_nonneg_left yr ha]
    · rcases le_total 0 (a+b) with h | h
      · linarith only [al,ar,bl,br,cl,cr,mul_le_mul_of_nonneg_left xr h, mul_le_mul_of_nonpos_left yl ha]
      · linarith only [al,ar,bl,br,cl,cr,mul_le_mul_of_nonpos_left zl h, mul_le_mul_of_nonneg_left yl hb]
    · linarith only [al,ar,bl,br,cl,cr,mul_le_mul_of_nonpos_left zl ha, mul_le_mul_of_nonpos_left xl hb]
  have hb : plane (a,b) (center (a,b) + (x,y)) ≤ 84 := by
    simp [plane,center]
    linarith only [hm,hq]
  omega

variable {P : Type} (p : P → Point)

theorem site_height (hp : ∀ q, ∃ c ∈ cells, ∃ t ∈ triangles, center c + t = p q) (i : Coord P) :
    height (site p i) ≤ 84 := by
  obtain ⟨c,hc,t,ht,e⟩ := hp i.2
  rw [site, ← e, add_assoc]
  exact height_bound c _ hc (vertex_mem ht _)

variable [Fintype P]

theorem multiplicity (hi : Function.Injective p) (s : Sites p) :
    #{i : Coord P | group p i = s} ≤ 3 := by
  have h : #{i : Coord P | group p i = s} ≤ #(univ : Finset Row) := by
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro i hi' j hj' h
    change i.1 = j.1 at h
    have e := congrArg Subtype.val ((mem_filter.mp hi').2.trans (mem_filter.mp hj').2.symm)
    change p i.2 + step i.1 = p j.2 + step j.1 at e
    rw [h] at e
    exact Prod.ext h (hi (add_right_cancel e))
  simpa [Row] using h

theorem mass_bound (hi : Function.Injective p) (hp : ∀ q, ∃ c ∈ cells, ∃ t ∈ triangles, center c + t = p q) (s : Sites p) :
    mass (group p) (amp p height T0) s ≤ 3 * maxWeight := by
  have h := sum_le_card_nsmul (univ.filter fun i => group p i = s)
    (fun i => (amp p height T0 i)^2) maxWeight (fun i _ => scale_limit (site_height p hp i))
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast multiplicity p hi s)
    (zero_le_one.trans maxWeight_ge))

end Qutrit
