module

public import Qutrit.Restriction

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

theorem cut_error (b : Row → ℂ) (hb : unitRow b) (u : Point → ℂ) (t : Point)
    {Y : ℝ} (hu : ∀ i, ‖u (t + step i)‖ ≤ Y) :
    ‖relation (cut b) u t - relation b u t‖ ≤ 2*eta*Y := by
  obtain ⟨j,hj⟩ := hb.2
  have he : cut b j = b j := by
    unfold cut
    split
    · rename_i hh
      linarith [eta_lt]
    · rfl
  rw [split_relation (cut b) j, split_relation b j, he, add_sub_add_right_eq_sub,
    tailSum, tailSum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i ∈ univ.erase j,
      ‖cut b i * u (t + step i) - b i * u (t + step i)‖ ≤ eta*Y := by
    intro i _
    unfold cut
    split
    · rename_i hi
      rw [zero_mul, zero_sub, norm_neg, norm_mul]
      exact mul_le_mul hi.le (hu i) (norm_nonneg _) eta_pos.le
    · rw [sub_self, norm_zero]
      exact mul_nonneg eta_pos.le ((norm_nonneg _).trans (hu i))
  have hx := sum_le_card_nsmul _ _ _ h
  simpa [card_erase_of_mem (mem_univ j), Row, two_smul, two_mul, add_mul] using hx

theorem inner_axis {u : Point} (hu : u ∈ inner) (j : Row) : |axis j u| ≠ 2 := by
  have hb := (mem_sdiff.mp hu).1
  simp only [ball, mem_filter, mem_product, mem_Icc, abs_le] at hb
  have h : |axis j u| ≤ 1 := by
    rw [abs_le]
    fin_cases j <;> simp [axis] <;> omega
  omega

theorem inner_disjoint :
    (cells : Set Point).PairwiseDisjoint (fun c => translate c inner) := by
  intro c _ d _ ne
  apply Finset.disjoint_left.mpr
  intro s hs ht
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
  obtain ⟨v, hv, e⟩ := mem_image.mp ht
  rcases shared_side c d u v (geometry_small.1 hu) (geometry_small.1 hv) e.symm ne with
    ⟨j, hj, _⟩ | ⟨j, hj, _⟩
  · exact inner_axis hu j hj
  · exact inner_axis hv j hj

variable {P : Type} (p : P → Point) (ξ : Row → ℂ)

theorem cover_mono (C : Finset Point) (A B : Point → Finset Point) (h : ∀ c, A c ⊆ B c) :
    (C.biUnion fun c => translate c (A c)) ⊆ C.biUnion fun c => translate c (B c) := by
  intro s hs
  obtain ⟨c,hc,ht⟩ := mem_biUnion.mp hs
  exact mem_biUnion.mpr ⟨c, hc, image_mono (center c + ·) (h c) ht⟩

theorem sum_scores (hξ : unitRow ξ) (y : Sites p → ℂ) :
    (∑ c ∈ cells, score (cut (adjusted ξ c)) (restrictCell p y c)) ≤
      patchMass boundary (extend p y) - 94/100 * patchMass interior (extend p y) := by
  simp only [score, sum_sub_distrib, ← Finset.mul_sum, translate_mass]
  have hi : patchMass interior (extend p y) =
      ∑ c ∈ cells, patchMass (translate c inner) (extend p y) := by
    unfold patchMass interior
    rw [sum_biUnion inner_disjoint]
  rw [hi]
  refine sub_le_sub ?_ le_rfl
  have hsub : (cells.biUnion fun c => translate c (used ξ c)) ⊆ boundary := by
    exact cover_mono cells (used ξ) (fun _ => rim) (fun c => active_subset (cut (adjusted ξ c)))
  have h := sum_le_sum_of_subset_of_nonneg (f := fun s => ‖extend p y s‖^2) hsub
    (fun _ _ _ => sq_nonneg _)
  rw [sum_biUnion (used_disjoint ξ hξ)] at h
  exact h

variable [Fintype P] [DecidableEq P] (x : Coord P → ℂ)

def radiusError := 2 * size (errorVec p x) + 2 * eta * size (coeff p x)

theorem cell_estimate (hex : ExactCell) (hp : covers p) (hξ : unitRow ξ)
    (hx : ∀ q, ∑ i, ξ i * x (i,q) = 0) (c : Point) (hc : c ∈ cells) :
    -loss (size (coeff p x)) (radiusError p x) ≤
      score (cut (adjusted ξ c)) (restrictCell p (coeff p x) c) := by
  have hY := size_nonneg (coeff p x)
  have hE := size_nonneg (errorVec p x)
  have hb := adjusted_unit ξ hξ c
  have hr : 0 ≤ radiusError p x := by
    have := eta_pos
    unfold radiusError
    positivity
  apply repair hex _ _ (cut_unit hb) hY hr (patch_control p hp _ c hc)
  intro t ht
  obtain ⟨q,hq⟩ := triangle_column p hp hc ht
  have hu (i : Row) : ‖restrictCell p (coeff p x) c (t + step i)‖ ≤ size (coeff p x) := by
    have eq : center c + (t + step i) = site p (i,q) := by simp [site, hq, add_assoc]
    rw [restrictCell, eq, extended_coord]
    exact coord_bound _ _
  have he := cut_error _ hb _ t hu
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans he)).trans
    (add_le_add_left (approximate p ξ x hp hξ hx hc ht) _)

theorem global_estimate (hex : ExactCell) (hp : covers p) (hr : (rows x).rank ≤ 2) :
    -(127 * loss (size (coeff p x)) (radiusError p x)) ≤
      patchMass boundary (extend p (coeff p x)) -
        94/100 * patchMass interior (extend p (coeff p x)) := by
  obtain ⟨b,hb,hj,hx⟩ := row_relation x hr
  have h : unitRow b := ⟨hb,hj⟩
  have hs := sum_le_sum (cell_estimate p b x hex hp h hx)
  rw [sum_const, center_count, nsmul_eq_mul] at hs
  refine le_trans ?_ (hs.trans (sum_scores p b h _))
  norm_num

end Qutrit
