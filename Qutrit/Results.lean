module

public import Qutrit.Classes

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

theorem range_size {X Y : Type} (f : X → Y) [Fintype (Set.range f)]
    (A : Finset Y) (he : Set.range f = (A : Set Y)) :
    Fintype.card (Set.range f) = #A := by
  rw [← card_univ]
  apply card_bij (fun i _ => i.val)
  · intro i _
    exact show i.val ∈ (A : Set Y) from he ▸ i.property
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro y hy
    have h : y ∈ Set.range f := by rw [he]; exact hy
    exact ⟨⟨y,h⟩,mem_univ _,rfl⟩

variable {P : Type} (p : P → Point)

theorem sites_range (hp : covers p) (hg : withinGrid p) :
    Set.range (site p) = ↑(cells.biUnion fun c => translate c cell) := by
  ext s
  change (∃ i, site p i = s) ↔ s ∈ cells.biUnion (fun c => translate c cell)
  rw [mem_biUnion]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨c,hc,t,ht,he⟩ := hg i.2
    refine ⟨c,hc,mem_image.mpr ⟨t + step i.1,vertex_mem ht _,?_⟩⟩
    rw [site, ← he, add_assoc]
  · rintro ⟨c,hc,hs⟩
    exact translated_sites p hp c hc hs

theorem region_size [Fintype P] (A B : Finset Point) (hs : A ⊆ B)
    (he : Set.range (site p) = ↑B) : countSites p A = #A := by
  apply card_bij (fun i _ => i.val)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro s hs'
    have hm : s ∈ Set.range (site p) := by
      rw [he]
      exact hs hs'
    exact ⟨⟨s,hm⟩,mem_filter.mpr ⟨mem_univ _,hs'⟩,rfl⟩

theorem count_region [Fintype P] (hp : covers p) (hg : withinGrid p)
    (A : Finset Point) (hs : A ⊆ cell) :
    countSites p (cells.biUnion fun c => translate c A) =
      #(cells.biUnion fun c => translate c A) :=
  region_size p _ _ (cover_mono cells (fun _ => A) (fun _ => cell) (fun _ => hs))
    (sites_range p hp hg)

theorem grid_data : GridData column_count := by
  have hp := grid_covers column_count
  have hg := grid_within column_count
  exact ⟨(range_size _ _ (sites_range _ hp hg)).trans sites_count,
    (count_region _ hp hg inner geometry_small.1).trans inner_count,
    (count_region _ hp hg rim geometry_small.2.1).trans boundary_count,
    grid_gaps _ hg, (range_size _ _ (range_labels _ hp hg)).trans codes_count⟩

theorem operator_certificate :
    (R column_count).PosSemidef ∧ (R column_count).rank = 1603 ∧
    (gamma (R column_count)).PosSemidef ∧ (gamma (R column_count)).rank = 2286 ∧
    (W column_count).IsHermitian ∧
    (W column_count * R column_count).trace = ↑((-21197/10000 : ℝ)) :=
  exact_operators column_count grid_data

theorem detection_certificate :
    (W column_count * rho column_count).trace =
    ↑((-21197/10000 : ℝ) / total (group (grid column_count)) (amp (grid column_count) height T0)) ∧
    ¬ ∃ A B : Matrix (Coord (Fin 1524)) (Coord (Fin 1524)) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ W column_count = A + gamma B :=
  exact_detection column_count grid_data

theorem full_from_cell (hex : ExactCell) :
    pptState (rho column_count) ∧ full (rho column_count) :=
  qutrit_state column_count grid_data hex

theorem all_dimensions_from_cell (hex : ExactCell) (n : ℕ) (hn : 1524 ≤ n) :
    ∃ A : Matrix (Coord (Fin n)) (Coord (Fin n)) ℂ, pptState A ∧ full A :=
  larger_dimensions column_count grid_data hex n hn

end Qutrit
