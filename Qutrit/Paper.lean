module
public import QutritDeep
public import Qutrit.Bridge
public import Qutrit.Checks
public import Qutrit.Choi

@[expose] public section
noncomputable section
namespace Qutrit
open Matrix Finset
open scoped ComplexOrder

theorem certified_cell : ExactCell :=
  reduced_local fun j hj hu => row_positive j hu (allRows j hj hu)

/-- Lemma on heights and the oriented common side. -/
theorem lemma_cells :
    (∀ c ∈ cells, ∀ u ∈ cell, (height (center c + u) : ℤ) = plane c (center c + u)) ∧
    (∀ c d u v, u ∈ cell → v ∈ cell → center c + u = center d + v → c ≠ d →
      signedContact c d u v ∨ signedContact d c v u) :=
  ⟨fun c hc u hu => cell_height c u hc hu, signed_shared_side⟩

/-- The local estimate for arbitrary nonzero complex coefficient rows. -/
theorem lemma_local (a : Row → ℂ) (u : Point → ℂ) (ha : a ≠ 0)
    (he : ∀ p ∈ triangles, relation a u p = 0) :
    94/100 * patchMass inner u ≤ patchMass (active a) u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun k => ‖a k‖) univ_nonempty
  have hp := (norm_pos_iff.mpr (show a i ≠ 0 from hi)).trans_le (hj i (mem_univ i))
  have hn := norm_pos_iff.mp hp
  let b := fun k => a k / a j
  have eb : active b = active a := by simp [active,b,hn]
  have hb : unitRow b := by
    refine ⟨fun k => ?_,j,?_⟩
    · rw [show b k = a k / a j from rfl, norm_div, div_le_one hp]
      exact hj _ (mem_univ _)
    · simp [b,hn]
  have er (p) (h : p ∈ triangles) : relation b u p = 0 := by
    unfold relation b
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, show (∑ k, a k * u (p + step k)) = 0 from he p h, zero_div]
  have hs := certified_cell b u hb er
  rwa [score, eb, sub_nonneg] at hs

theorem lemma_repair (a : Row → ℂ) (u : Point → ℂ) (ha : unitRow a) (Y r : ℝ)
    (hu : √(patchMass cell u) ≤ Y) (he : ∀ p ∈ triangles, ‖relation a u p‖ ≤ r) :
    -200*Y*r-10000*r^2 ≤ patchMass (active a) u - 94/100 * patchMass inner u := by
  have hY := (Real.sqrt_nonneg _).trans hu
  have hr := (norm_nonneg _).trans (he (0,0) (by decide))
  have hs := repair certified_cell a u ha hY hr ((Real.sqrt_le_iff.mp hu).2) he
  rw [show -200*Y*r-10000*r^2 = -loss Y r by unfold loss; ring]
  exact hs

abbrev System := Coord (Fin 1524)
abbrev positions := grid column_count

theorem proposition_sum (x : System → ℂ) (hr : (rows x).rank ≤ 2) :
    let y := coeff positions x
    let Y := size y
    let r := 2 * size (errorVec positions x) + 2 * eta * Y;
    -(127 * (200*Y*r + 10000*r^2)) ≤
      patchMass boundary (extend positions y) - 94/100 * patchMass interior (extend positions y) :=
  global_estimate positions x certified_cell (grid_covers _) hr

def pptNumbers (n : ℕ) : Set ℕ :=
  {k | ∃ M : Matrix (Coord (Fin n)) (Coord (Fin n)) ℂ, pptState M ∧
    IsLeast {l | ensemble M l} k}

theorem ppt_maximum (n : ℕ) (hn : 1524 ≤ n) : IsGreatest (pptNumbers n) 3 := by
  obtain ⟨M,hM,hf⟩ := all_dimensions_from_cell certified_cell n hn
  refine ⟨⟨M,hM,hf.1,fun _ h => full_minimal hf h⟩,?_⟩
  rintro k ⟨N,hN,hk⟩
  exact hk.2 (bound_all_states N hN)

theorem witness_margin (x : System → ℂ) (hr : (rows x).rank ≤ 2) :
    energy x / (60000 * 10^4368) ≤ quad (W column_count) x :=
  exact_margin column_count certified_cell x hr

theorem witness_map :
    ∃ Φ : Channel (Fin 1524), choi Φ = W column_count ∧ positiveAt Φ 2 ∧ indecomposable Φ :=
  ⟨blockMap _, choi_blocks _, blockMap_two _ operator_certificate.2.2.2.2.1
    (two_block_positive positions certified_cell (grid_covers _) (grid_injective _) (grid_within _)),
    indecomp_of_choi _ detection_certificate.2⟩

theorem normalized_identity :
    rho column_count = ((R column_count).trace)⁻¹ • R column_count := by
  unfold rho R lattice density
  rw [state_trace]
  ext i j : 1
  rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]
  rfl

/-- Theorem on the maximum, the two explicit operators and the associated map. -/
theorem main_theorem :
    (∀ n : ℕ, 1524 ≤ n → IsGreatest (pptNumbers n) 3) ∧
    (∀ i j, ∃ m : ℕ, R column_count i j = (m : ℂ)) ∧
    (∀ i j, ∃ q : ℚ, W column_count i j = (q : ℂ)) ∧
    (W column_count)ᵀ = W column_count ∧
    (R column_count).PosSemidef ∧ (gamma (R column_count)).PosSemidef ∧
    (R column_count).rank = 1603 ∧ (gamma (R column_count)).rank = 2286 ∧
    (W column_count * R column_count).trace = ↑((-21197/10000 : ℝ)) ∧
    (∀ x : System → ℂ, (rows x).rank ≤ 2 →
      energy x / (60000 * 10^4368) ≤ quad (W column_count) x) ∧
    rho column_count = ((R column_count).trace)⁻¹ • R column_count ∧
    (pptState (rho column_count) ∧ full (rho column_count)) ∧
    (∃ Φ : Channel (Fin 1524), choi Φ = W column_count ∧ positiveAt Φ 2 ∧ indecomposable Φ) := by
  obtain ⟨hp,hr,hg,hgr,_,ht⟩ := operator_certificate
  exact ⟨ppt_maximum,lattice_integral positions,detector_rational positions,
    detector_symmetric positions,hp,hg,hr,hgr,ht,witness_margin,normalized_identity,
    full_from_cell certified_cell,witness_map⟩

end Qutrit
