module

public import Qutrit.Main

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

theorem triangle_bounds {u : Point} (hu : u ∈ triangles) :
    -2 ≤ u.1 ∧ u.1 ≤ 1 ∧ -2 ≤ u.2 ∧ u.2 ≤ 1 ∧ -2 ≤ u.1+u.2 ∧ u.1+u.2 ≤ 1 := by
  have h := (mem_filter.mp hu).1
  have hx := vertex_mem hu 1
  have hy := vertex_mem hu 2
  simp [step, cell, ball, abs_le] at h hx hy
  omega

theorem triangle_disjoint (C : Finset Point) :
    (C : Set Point).PairwiseDisjoint (fun c => translate c triangles) := by
  intro c _ d _ ne
  apply disjoint_left.mpr
  intro s hs ht
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
  obtain ⟨v, hv, e⟩ := mem_image.mp ht
  have h := neighbor_offsets c d u v (mem_filter.mp hu).1 (mem_filter.mp hv).1 e.symm ne
  have ha := triangle_bounds hu
  have hb := triangle_bounds hv
  simp only [Prod.ext_iff, center, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at e h
  omega

theorem union_count (A C : Finset Point)
    (hd : (C : Set Point).PairwiseDisjoint (fun c => translate c A)) :
    #(C.biUnion fun c => translate c A) = #C * #A := by
  have he (c) : #(translate c A) = #A := card_image_of_injective A (add_right_injective _)
  rw [card_biUnion hd]
  simp only [he, sum_const, smul_eq_mul]

theorem column_count : #columns = 1524 := by
  rw [columns, union_count _ _ (triangle_disjoint cells), center_count, local_counts.2.1]

theorem inner_count : #interior = 762 := by
  rw [interior, union_count _ _ inner_disjoint, center_count, local_counts.2.2.1]

theorem plane_step (c t : Point) (i : Row) :
    plane c (t + step i) = plane c t + slope c i := by
  fin_cases i <;> simp [step, slope, plane] <;> ring

theorem slope_distance (c d u : Point) (h : contact c d u) (i j : Row) :
    slope c i - slope d i - (slope c j - slope d j) ≤ 1 ∧
    slope d i - slope c i - (slope d j - slope c j) ≤ 1 := by
  obtain ⟨k,_,he⟩ := h
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k
    · subst j; omega
    · have := he j hj
      omega
  · have := he i hi
    by_cases hj : j = k
    · subst j; omega
    · have := he j hj
      omega

theorem plane_le_height (c t : Point) (hc : c ∈ cells) : plane c t ≤ height t := by
  have h : (plane c t).toNat ≤ height t :=
    Finset.le_sup (f := fun d => (plane d t).toNat) hc
  omega

theorem gap_at (c d t u : Point) (hc : c ∈ cells) (hd : d ∈ cells)
    (ht : t ∈ triangles) (hu : u ∈ triangles) (i j : Row)
    (he : center c + t + step j = center d + u + step i) :
    let x := height (center c+t+step i) + height (center d+u+step j)
    let y := 2 * height (center c+t+step j)
    x = y ∨ x = y + 1 := by
  have h1 := triangle_height c t hc ht i
  have h2 := triangle_height d u hd hu j
  have h3 := triangle_height c t hc ht j
  have h4 := triangle_height d u hd hu i
  rw [← he] at h4
  have h5 := plane_le_height c (center d + u + step j) hc
  have h6 := congrArg (plane c) he
  rw [plane_step] at h5
  rw [plane_step, plane_step] at h6
  have hs : slope c i - slope d i - (slope c j - slope d j) ≤ 1 := by
    by_cases h : c = d
    · subst d; omega
    rw [add_assoc, add_assoc (center d)] at he
    rcases shared_side c d _ _ (vertex_mem ht j) (vertex_mem hu i) he h with hp | hp
    · exact (slope_distance _ _ _ hp i j).1
    · exact (slope_distance _ _ _ hp i j).2
  dsimp only
  omega

theorem grid_gaps {P : Type} (p : P → Point) (hp : withinGrid p) : binaryGaps p := by
  intro i j h
  obtain ⟨c,hc,t,ht,eq⟩ := hp i.2
  obtain ⟨d,hd,u,hu,eq'⟩ := hp j.2
  have he := congrArg Subtype.val ((same_base p i j).mpr h)
  change p i.2 + step j.1 = p j.2 + step i.1 at he
  rw [← eq, ← eq'] at he
  simp only [site, base, sub_add_cancel, ← eq, ← eq']
  exact gap_at c d t u hc hd ht hu i.1 j.1 he

theorem unconditional_ppt : pptState (rho column_count) := by
  have h := grid_gaps _ (grid_within column_count)
  exact normalized (group (grid column_count)) _ Set.rangeFactorization_surjective
    (amp_pos _ _ _ T_pos) (lattice_ppt _ _ _ _ T_gt (parity_gap _ h))

theorem grid_margin (hex : ExactCell) (x : Coord (Fin 1524) → ℂ) (hr : (rows x).rank ≤ 2) :
    energy x / (60000 * 10^4368) ≤ quad (W column_count) x :=
  exact_margin column_count hex x hr

end Qutrit
