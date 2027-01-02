module

public import Qutrit.Rotation
public import Qutrit.Segments
public import Qutrit.Phase

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

theorem orient_cell (i j : Row) (a : Row → ℂ) (u : Point → ℂ)
    (hu : ∀ p ∈ triangles, relation a u p = 0) :
    ∃ (σ : Equiv.Perm Row) (v : Point → ℂ), σ i = j ∧ score (a ∘ σ) v = score a u ∧
      patchMass inner v = patchMass inner u ∧ ∀ p ∈ triangles, relation (a ∘ σ) v p = 0 := by
  have ti (w : Point → ℂ) : patchMass inner (w ∘ turn) = patchMass inner w := by
    have hi : inner.image turn = inner := by decide
    unfold patchMass
    conv_rhs => rw [← hi, sum_image turn_inj.injOn]
    rfl
  have cases : ∀ k l : Row, k = l ∨ shift k = l ∨ shift (shift k) = l := by decide
  rcases cases i j with h|h|h
  · exact ⟨Equiv.refl _, u, h, rfl, rfl, hu⟩
  · exact ⟨shift, u ∘ turn, h, turn_score a u, ti u, turn_relation a u hu⟩
  · exact ⟨shift.trans shift, (u ∘ turn) ∘ turn, h,
      (turn_score (a ∘ shift) (u ∘ turn)).trans (turn_score a u),
      (ti (u ∘ turn)).trans (ti u), turn_relation _ _ (turn_relation a u hu)⟩

theorem degenerate_mass (a : Row → ℂ) (ha : unitRow a) (hz : ∃ i, a i = 0)
    (u : Point → ℂ) (hu : ∀ p ∈ triangles, relation a u p = 0) :
    patchMass inner u ≤ patchMass (active a) u := by
  obtain ⟨j,hj⟩ := hz
  obtain ⟨σ,v,e,hs,hi,hv⟩ := orient_cell 2 j a u hu
  let b := a ∘ σ
  have h2 : b 2 = 0 := by simp [b,e,hj]
  by_cases both : b 0 ≠ 0 ∧ b 1 ≠ 0
  · have he := horizontal_mass b both.1 both.2 h2 v hv
    unfold score at hs
    change patchMass inner v ≤ patchMass (active (a ∘ σ)) v at he
    linarith
  obtain ⟨k,hk⟩ := ha.2
  have kn : a k ≠ 0 := norm_ne_zero_iff.mp (by rw [hk]; norm_num)
  have only (i : Row) (ne : i ≠ k) : a i = 0 := by
    by_contra h
    obtain ⟨l,rfl⟩ := σ.surjective k
    obtain ⟨m,rfl⟩ := σ.surjective i
    have dl : m ≠ l := fun z => ne (congrArg σ z)
    change b l ≠ 0 at kn
    change b m ≠ 0 at h
    fin_cases l <;> fin_cases m <;> first
      | exact (dl rfl).elim
      | exact (kn h2).elim
      | exact (h h2).elim
      | exact both ⟨kn,h⟩
      | exact both ⟨h,kn⟩
  rw [single_term a k kn only u hu]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem exact_cell_of_net
    (h : ∀ a < 8, ∀ b < 8, ∀ r < 9, ∀ s < 9, (net gramCoeff a b r s).PosDef) :
    ExactCell := by
  intro a u ha hu
  by_cases hn : ∀ i, a i ≠ 0
  · obtain ⟨j,hj⟩ := ha.2
    obtain ⟨σ,v,e,hs,_,hv⟩ := orient_cell 0 j a u hu
    rw [← hs]
    exact three_term h _ (by simp [e,hj]) (fun i => ha.1 (σ i)) (fun i => hn (σ i)) _ hv
  · push Not at hn
    have he := degenerate_mass a ha hn u hu
    have hi : 0 ≤ patchMass inner u := sum_nonneg fun _ _ => sq_nonneg _
    unfold score
    linarith

end Qutrit
