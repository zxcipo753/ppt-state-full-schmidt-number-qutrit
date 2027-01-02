module

public import Qutrit.Gram

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def twist (b c : ℂ) (u : Point → ℂ) (s : Point) := b ^ s.1 * c ^ s.2 * u s

theorem twist_mass {b c : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (A : Finset Point) (u : Point → ℂ) : patchMass A (twist b c u) = patchMass A u := by
  simp [patchMass, twist, norm_zpow, hb, hc]

theorem unit_phase {z w : ℂ} (hz : z ≠ 0) (hw : ‖w‖ = 1) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ w * (‖z‖ : ℂ) * b = z := by
  have h : ‖w * (‖z‖ : ℂ)‖ = ‖z‖ := by
    rw [norm_mul, hw, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), one_mul]
  have hn := norm_ne_zero_iff.mpr hz
  exact ⟨z / (w * (‖z‖ : ℂ)), by rw [norm_div, h, div_self hn],
    mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [h]; exact hn : ‖w * (‖z‖ : ℂ)‖ ≠ 0))⟩

theorem remove_phases (a : Row → ℂ) (h0 : ‖a 0‖ = 1) (hn : ∀ i, a i ≠ 0)
    (u : Point → ℂ) (hu : ∀ p ∈ triangles, relation a u p = 0) :
    ∃ v : Point → ℂ, realRec ‖a 1‖ ‖a 2‖ v ∧ ∀ A, patchMass A v = patchMass A u := by
  obtain ⟨b, hb, eb⟩ := unit_phase (hn 1) h0
  obtain ⟨c, hc, ec⟩ := unit_phase (hn 2) h0
  have b0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
  have c0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  refine ⟨twist b c u, ?_, fun A => twist_mass hb hc A u⟩
  intro p hp
  have he := hu p hp
  simp [relation, Row, Fin.sum_univ_succ, step] at he
  simp [twist, step, zpow_add_one₀ b0, zpow_add_one₀ c0]
  apply mul_left_cancel₀ (hn 0)
  rw [← eb, ← ec, show p + ((0,0) : Point) = p by exact add_zero p] at he
  linear_combination b ^ p.1 * c ^ p.2 * he

theorem three_term (h : ∀ a < 8, ∀ b < 8, ∀ r < 9, ∀ s < 9, (net gramCoeff a b r s).PosDef)
    (a : Row → ℂ) (h0 : ‖a 0‖ = 1) (ha : ∀ i, ‖a i‖ ≤ 1) (hn : ∀ i, a i ≠ 0)
    (u : Point → ℂ) (hu : ∀ p ∈ triangles, relation a u p = 0) : 0 ≤ score a u := by
  obtain ⟨v,hv,hm⟩ := remove_phases a h0 hn u hu
  have hx := norm_pos_iff.mpr (hn 1)
  have hy := norm_pos_iff.mpr (hn 2)
  have hd := gram_positive h _ _ hx.le (ha 1) hy.le (ha 2)
  have hq : 0 ≤ quad (polynomial gramCoeff ‖a 1‖ ‖a 2‖) (v ∘ freeSite) :=
    (Complex.nonneg_iff.mp (hd.posSemidef.dotProduct_mulVec_nonneg _)).1
  have he : active a = rim := filter_true_of_mem fun _ _ =>
    ⟨⟨0,1,by decide,hn 0,hn 1⟩,fun j _ => hn j⟩
  rw [gram_mass hx hy v hv, hm, hm] at hq
  rw [score, he]
  linarith

end Qutrit
