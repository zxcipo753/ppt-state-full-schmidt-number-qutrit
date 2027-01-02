module

public import Qutrit.Hexagon

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def shift : Equiv.Perm Row where
  toFun := ![1,2,0]
  invFun := ![2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def turn (s : Point) : Point := (-s.1-s.2, s.1)

theorem turn_inj : Function.Injective turn := by
  intro s t h
  simp only [turn, Prod.ext_iff] at *
  omega

theorem turn_axis (i : Row) (s : Point) : axis (shift i) (turn s) = axis i s := by
  fin_cases i <;> simp [axis, shift, turn]

theorem turn_active (a : Row → ℂ) : (active (a ∘ shift)).image turn = active a := by
  have hr : rim.image turn = rim := by decide
  unfold active
  conv_rhs => rw [← hr, filter_image]
  congr 1
  apply filter_congr
  intro t _
  constructor
  · rintro ⟨⟨i,j,ne,hi,hj⟩,h⟩
    refine ⟨⟨shift i,shift j,shift.injective.ne ne,hi,hj⟩, ?_⟩
    intro k hk
    obtain ⟨l,rfl⟩ := shift.surjective k
    rw [turn_axis] at hk
    exact h l hk
  · rintro ⟨⟨i,j,ne,hi,hj⟩,h⟩
    obtain ⟨l,rfl⟩ := shift.surjective i
    obtain ⟨m,rfl⟩ := shift.surjective j
    exact ⟨⟨l,m,fun e => ne (congrArg shift e),hi,hj⟩,
      fun k hk => h (shift k) (by rw [turn_axis]; exact hk)⟩

theorem turn_score (a : Row → ℂ) (u : Point → ℂ) :
    score (a ∘ shift) (u ∘ turn) = score a u := by
  have hi : inner.image turn = inner := by decide
  unfold score patchMass
  conv_rhs => rw [← turn_active, ← hi, sum_image turn_inj.injOn, sum_image turn_inj.injOn]
  rfl

theorem turn_relation (a : Row → ℂ) (u : Point → ℂ)
    (hu : ∀ p ∈ triangles, relation a u p = 0) :
    ∀ p ∈ triangles, relation (a ∘ shift) (u ∘ turn) p = 0 := by
  have mem : ∀ t ∈ triangles, turn t - step 1 ∈ triangles := by decide
  intro p hp
  have he (i : Row) : turn (p + step i) = turn p - step 1 + step (shift i) := by
    fin_cases i <;> simp [turn, step, shift, Prod.ext_iff] <;> omega
  simp only [relation, Function.comp_apply, he]
  exact (Equiv.sum_comp shift (fun i => a i * u (turn p - step 1 + step i))).trans
    (hu _ (mem p hp))

end Qutrit
