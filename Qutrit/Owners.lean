module

public import Qutrit.GridProof

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def orderKey (a : Point) : ℤ := 2*a.1 + a.2

/-- Keep the first copy of a site in order of increasing 2a+b. -/
def owned (A : Finset Point) (a : Point) := A.filter fun t =>
  ¬ (t.1+t.2 = -2 ∧ -6 < a.1 ∧ -6 < a.1+a.2) ∧
  ¬ (t.1 = -2 ∧ -6 < a.2 ∧ -6 < a.1+a.2) ∧
  ¬ (t.2 = -2 ∧ -6 < a.1 ∧ a.2 < 6)

private def rimList : List Point :=
  [(-2,0),(-2,1),(-2,2),(-1,-1),(-1,2),(0,-2),(0,2),(1,-2),(1,1),(2,-2),(2,-1),(2,0)]

private def cellList : List Point :=
  [(-2,0),(-2,1),(-2,2),(-1,-1),(-1,0),(-1,1),(-1,2),(0,-2),(0,-1),
    (0,0),(0,1),(0,2),(1,-2),(1,-1),(1,0),(1,1),(2,-2),(2,-1),(2,0)]

private def cellsList : List Point :=
  ((List.range 13).flatMap fun i =>
    (List.range 13).map fun j => ((i : ℤ) - 6, (j : ℤ) - 6)).filter
      fun s => decide (|s.1 + s.2| ≤ 6)

private def keepOwned (a t : Point) : Bool :=
  decide (¬ (t.1+t.2 = -2 ∧ -6 < a.1 ∧ -6 < a.1+a.2) ∧
    ¬ (t.1 = -2 ∧ -6 < a.2 ∧ -6 < a.1+a.2) ∧
    ¬ (t.2 = -2 ∧ -6 < a.1 ∧ a.2 < 6))

private theorem card_filter_list (L : List Point) (hnd : L.Nodup) (p : Point → Bool) :
    #(L.toFinset.filter (fun t => p t = true)) = (L.filter p).length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, filter_insert, List.filter_cons]
    by_cases hp : p a = true
    · have ha : a ∉ l.toFinset.filter (fun t => p t = true) :=
        fun hm => hnd.1 (List.mem_toFinset.mp (mem_filter.mp hm).1)
      simp [hp, card_insert_of_notMem ha, ih hnd.2]
    · simp [Bool.eq_false_iff.mpr hp, ih hnd.2]

private theorem card_owned_list (L : List Point) (hnd : L.Nodup) (a : Point) :
    #(owned L.toFinset a) = (L.filter (keepOwned a)).length := by
  have hf : owned L.toFinset a = L.toFinset.filter (fun t => keepOwned a t = true) :=
    filter_congr fun t _ => by simp [keepOwned, imp_iff_not_or]
  rw [hf]
  exact card_filter_list L hnd (keepOwned a)

set_option maxRecDepth 2000000 in
theorem owned_counts :
    (∑ c ∈ cells, #(owned rim c)) = 714 ∧
    (∑ c ∈ cells, #(owned cell c)) = 1603 := by
  have hcells : cellsList.toFinset = cells := by decide
  have hcells_nd : cellsList.Nodup := by decide
  have hrim : rimList.toFinset = rim := by decide
  have hrim_nd : rimList.Nodup := by decide
  have hcell : cellList.toFinset = cell := by decide
  have hcell_nd : cellList.Nodup := by decide
  have h1 : (∑ c ∈ cells, #(owned rim c)) =
      (cellsList.map fun c => (rimList.filter (keepOwned c)).length).sum := by
    rw [← hcells, List.sum_toFinset _ hcells_nd]
    exact congrArg List.sum (List.map_congr_left fun c _ => by rw [← hrim, card_owned_list rimList hrim_nd c])
  have h2 : (∑ c ∈ cells, #(owned cell c)) =
      (cellsList.map fun c => (cellList.filter (keepOwned c)).length).sum := by
    rw [← hcells, List.sum_toFinset _ hcells_nd]
    exact congrArg List.sum (List.map_congr_left fun c _ => by rw [← hcell, card_owned_list cellList hcell_nd c])
  rw [h1, h2]
  constructor <;> decide

theorem earlier_copy (A : Finset Point) (hr : rim ⊆ A) (hs : A ⊆ cell)
    (c t : Point) (hc : c ∈ cells) (ht : t ∈ A) (hn : t ∉ owned A c) :
    ∃ d ∈ cells, orderKey d < orderKey c ∧ center c + t ∈ translate d A := by
  rw [owned, mem_filter] at hn
  have hn' := fun h => hn ⟨ht,h⟩
  have h := hs ht
  simp only [cells, cell, ball, mem_filter, mem_product, mem_Icc, abs_le] at hc h
  by_cases h1 : t.1+t.2 = -2 ∧ -6 < c.1 ∧ -6 < c.1+c.2
  · refine ⟨(c.1-1,c.2), ?_, ?_, mem_image.mpr ⟨(t.1+2,t.2+2), hr ?_, ?_⟩⟩ <;>
      simp [cells, cell, rim, ball, mem_sdiff, mem_filter, mem_product, mem_Icc,
        abs_le, orderKey, Prod.ext_iff, center, Prod.fst_add, Prod.snd_add] <;> omega
  by_cases h2 : t.1 = -2 ∧ -6 < c.2 ∧ -6 < c.1+c.2
  · refine ⟨(c.1,c.2-1), ?_, ?_, mem_image.mpr ⟨(t.1+4,t.2-2), hr ?_, ?_⟩⟩ <;>
      simp [cells, cell, rim, ball, mem_sdiff, mem_filter, mem_product, mem_Icc,
        abs_le, orderKey, Prod.ext_iff, center, Prod.fst_add, Prod.snd_add] <;> omega
  have h3 : t.2 = -2 ∧ -6 < c.1 ∧ c.2 < 6 := by
    by_contra h3
    exact hn' ⟨h1,h2,h3⟩
  refine ⟨(c.1-1,c.2+1), ?_, ?_, mem_image.mpr ⟨(t.1-2,t.2+4), hr ?_, ?_⟩⟩ <;>
    simp [cells, cell, rim, ball, mem_sdiff, mem_filter, mem_product, mem_Icc,
      abs_le, orderKey, Prod.ext_iff, center, Prod.fst_add, Prod.snd_add] <;> omega

theorem owned_disjoint (A : Finset Point) (hs : A ⊆ cell) :
    (cells : Set Point).PairwiseDisjoint fun c => translate c (owned A c) := by
  intro c hc d hd ne
  apply disjoint_left.mpr
  intro s hu0 hv0
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hu0
  obtain ⟨v,hv,e⟩ := mem_image.mp hv0
  obtain ⟨hu,h1⟩ := mem_filter.mp hu
  obtain ⟨hv,h2⟩ := mem_filter.mp hv
  have ha := hs hu
  have hb := hs hv
  have hoff := neighbor_offsets c d u v ha hb e.symm ne
  change c ∈ cells at hc
  change d ∈ cells at hd
  simp only [cell,cells,ball,mem_filter,mem_product,mem_Icc,abs_le] at ha hb hc hd
  simp only [Prod.ext_iff,center,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at e hoff
  rcases hoff with h | h | h | h | h | h <;> omega

theorem owned_union (A : Finset Point) (hr : rim ⊆ A) (hs : A ⊆ cell) :
    (cells.biUnion fun c => translate c A) = cells.biUnion fun c => translate c (owned A c) := by
  apply Subset.antisymm _ (cover_mono cells (owned A) (fun _ => A) (fun _ => filter_subset _ _))
  intro s h
  rw [mem_biUnion] at h ⊢
  let B := cells.filter fun c => s ∈ translate c A
  have hn : B.Nonempty := h.imp fun _ he => mem_filter.mpr he
  obtain ⟨c,hc,hm⟩ := exists_min_image B orderKey hn
  obtain ⟨hc,ht⟩ := mem_filter.mp hc
  obtain ⟨t,ht,he⟩ := mem_image.mp ht
  refine ⟨c,hc,mem_image.mpr ⟨t,?_,he⟩⟩
  by_contra hw
  obtain ⟨d,hd,hl,he'⟩ := earlier_copy A hr hs c t hc ht hw
  rw [he] at he'
  exact hl.not_ge (hm d (mem_filter.mpr ⟨hd,he'⟩))

theorem unique_count (A : Finset Point) (hr : rim ⊆ A) (hs : A ⊆ cell) :
    #(cells.biUnion fun c => translate c A) = ∑ c ∈ cells, #(owned A c) := by
  rw [owned_union A hr hs, card_biUnion (owned_disjoint A hs)]
  exact sum_congr rfl fun c _ => card_image_of_injective _ (add_right_injective _)

theorem boundary_count : #boundary = 714 :=
  (unique_count rim (Subset.refl _) geometry_small.2.1).trans owned_counts.1

theorem sites_count : #(cells.biUnion fun c => translate c cell) = 1603 :=
  (unique_count cell geometry_small.2.1 (Subset.refl _)).trans owned_counts.2

end Qutrit
