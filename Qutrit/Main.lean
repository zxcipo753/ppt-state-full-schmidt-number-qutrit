module

public import Qutrit.Obstruction
public import Qutrit.Embedding

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def numbering (A : Finset Point) {n : ℕ} (h : #A = n) : Fin n ≃ A :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans h)).symm

def grid (h : #columns = 1524) (i : Fin 1524) : Point := numbering columns h i

theorem grid_injective (h : #columns = 1524) : Function.Injective (grid h) :=
  Subtype.val_injective.comp (numbering columns h).injective

theorem numbering_onto (A : Finset Point) {n : ℕ} (h : #A = n) :
    ∀ t ∈ A, ∃ i, (numbering A h i).val = t := by
  intro t ht
  obtain ⟨i,hi⟩ := (numbering A h).surjective ⟨t,ht⟩
  exact ⟨i, congrArg Subtype.val hi⟩

theorem grid_covers (h : #columns = 1524) : covers (grid h) := numbering_onto columns h

theorem decompose_column (C : Finset Point) (q : Point)
    (hq : q ∈ C.biUnion (fun c => translate c triangles)) :
    ∃ c ∈ C, ∃ t ∈ triangles, center c + t = q := by
  obtain ⟨c,hc,hq⟩ := mem_biUnion.mp hq
  exact ⟨c,hc,mem_image.mp hq⟩

theorem numbering_within (C : Finset Point) {n : ℕ}
    (h : #(C.biUnion (fun c => translate c triangles)) = n) (i : Fin n) :
    ∃ c ∈ C, ∃ t ∈ triangles, center c + t =
      (numbering (C.biUnion (fun c => translate c triangles)) h i).val :=
  decompose_column C _ (numbering _ h i).property

theorem grid_within (h : #columns = 1524) : withinGrid (grid h) := numbering_within cells h

variable (h : #columns = 1524)

def R := lattice (grid h) height T0
def W := detector (grid h)
def rho := density (group (grid h)) (amp (grid h) height T0)

/-- Only finite statements about the prescribed grid. -/
def GridData : Prop :=
  Fintype.card (Sites (grid h)) = 1603 ∧
  countSites (grid h) interior = 762 ∧ countSites (grid h) boundary = 714 ∧
  binaryGaps (grid h) ∧ Fintype.card (Classes (grid h) (parity (grid h))) = 2286

theorem exact_operators (d : GridData h) :
    (R h).PosSemidef ∧ (R h).rank = 1603 ∧ (gamma (R h)).PosSemidef ∧
    (gamma (R h)).rank = 2286 ∧ (W h).IsHermitian ∧
    (W h * R h).trace = ↑((-21197/10000 : ℝ)) := by
  obtain ⟨hn,hi,hb,hg,hk⟩ := d
  have he := parity_gap _ hg
  exact ⟨state_psd _ _,
    (state_rank (group (grid h)) _ Set.rangeFactorization_surjective
      (amp_pos _ height T0 T_pos)).trans hn,
    lattice_ppt _ _ T0 _ T_gt he, (gamma_rank _ _ T0 _ T_gt he).trans hk,
    witness_hermitian _ _ _ _, detector_trace _ hn hi hb⟩

theorem exact_margin (hex : ExactCell) (x : Coord (Fin 1524) → ℂ) (hr : (rows x).rank ≤ 2) :
    energy x / (60000 * 10^4368) ≤ quad (W h) x :=
  margin _ hex (grid_covers h) (grid_injective h) (grid_within h) x hr

theorem exact_detection (d : GridData h) :
    (W h * rho h).trace = ↑((-21197/10000 : ℝ) / total (group (grid h)) (amp (grid h) height T0)) ∧
    ¬ ∃ A B : Matrix (Coord (Fin 1524)) (Coord (Fin 1524)) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ W h = A + gamma B := by
  obtain ⟨hn,hi,hb,hg,_⟩ := d
  refine ⟨?_, no_decomposition _ hg hn hi hb⟩
  rw [W, detector, rho, normalized_pairing (group (grid h)) _ Set.rangeFactorization_surjective
    (amp_pos _ _ _ T_pos), charge_total _ hn hi hb]

theorem qutrit_state (d : GridData h) (hex : ExactCell) :
    pptState (rho h) ∧ full (rho h) := by
  have ho : Function.Surjective (group (grid h)) := Set.rangeFactorization_surjective
  have ha := amp_pos (grid h) height T0 T_pos
  have hp := (exact_operators h d).2.2.1
  have hw := two_block_positive _ hex (grid_covers h) (grid_injective h) (grid_within h)
  have hn := charge_total _ d.1 d.2.1 d.2.2.1
  refine ⟨normalized _ _ ho ha hp, detected_full _ _ ho ha _ _ ?_ hw⟩
  rw [hn]
  norm_num

theorem larger_dimensions (d : GridData h) (hex : ExactCell) (n : ℕ) (hn : 1524 ≤ n) :
    ∃ A : Matrix (Coord (Fin n)) (Coord (Fin n)) ℂ, pptState A ∧ full A := by
  obtain ⟨hp,hf⟩ := qutrit_state h d hex
  exact ⟨embed (Fin.castLEEmb hn) (rho h), embed_ppt _ hp, embed_full _ hf⟩

end Qutrit
