module

public import Qutrit.Arithmetic

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

theorem interior_not_boundary (C : Finset Point) :
    Disjoint (C.biUnion fun c => translate c inner) (C.biUnion fun c => translate c rim) := by
  apply disjoint_left.mpr
  intro s hi hb
  have hi' : ∃ c ∈ C, s ∈ translate c inner := mem_biUnion.mp hi
  have hb' : ∃ c ∈ C, s ∈ translate c rim := mem_biUnion.mp hb
  obtain ⟨c,_,hu0⟩ := hi'
  obtain ⟨d,_,hv0⟩ := hb'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hu0
  obtain ⟨v,hv,e⟩ := mem_image.mp hv0
  by_cases h : c = d
  · subst d
    have hh : v = u := add_left_cancel e
    subst v
    exact disjoint_left.mp geometry_small.2.2 hu hv
  have hoff := neighbor_offsets c d u v (geometry_small.1 hu) (geometry_small.2.1 hv) e.symm h
  have ha := (mem_sdiff.mp hu).1
  have hb0 := geometry_small.2.1 hv
  simp only [cell,ball,mem_filter,mem_product,mem_Icc,abs_le] at ha hb0
  simp only [Prod.ext_iff,center,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at e hoff
  omega

variable {P : Type} (p : P → Point)

theorem sign_aux (A B : Finset Point) (h : Disjoint A B) (s : Sites p) :
    flag p B s - 94/100 * flag p A s + delta < 0 ↔ s.val ∈ A := by
  by_cases hi : s.val ∈ A
  · have hb : s.val ∉ B := disjoint_left.mp h hi
    norm_num [flag, hi, hb, delta]
  · by_cases hb : s.val ∈ B <;> norm_num [flag, hi, hb, delta]

theorem charge_sign (s : Sites p) : charge p s < 0 ↔ s.val ∈ interior :=
  sign_aux p _ _ (interior_not_boundary cells) s

variable [Fintype P]

def siteEigenvalue (s : Sites p) := charge p s / mass (group p) (amp p height T0) s

theorem negative_lines :
    #{s : Sites p | siteEigenvalue p s < 0} = countSites p interior := by
  apply congrArg Finset.card
  apply filter_congr
  intro s _
  have hm := mass_pos (group p) _ Set.rangeFactorization_surjective
    (amp_pos p height T0 T_pos) s
  rw [siteEigenvalue, div_lt_iff₀ hm, zero_mul, charge_sign]

theorem negative_site_certificate :
    W column_count * V (grid column_count) =
      V (grid column_count) * weights (siteEigenvalue (grid column_count)) ∧
    #{s : Sites (grid column_count) | siteEigenvalue (grid column_count) s < 0} = 762 :=
  ⟨eigen_sites (group (grid column_count)) _ _ _ Set.rangeFactorization_surjective
    (amp_pos _ height T0 T_pos), (negative_lines _).trans grid_data.2.1⟩

theorem normalized_negative :
    (W column_count * rho column_count).trace.re < 0 := by
  rw [detection_certificate.1, Complex.ofReal_re]
  exact div_neg_of_neg_of_pos (by norm_num)
    (total_pos (group (grid column_count)) _ Set.rangeFactorization_surjective
      (amp_pos _ height T0 T_pos))

end Qutrit
