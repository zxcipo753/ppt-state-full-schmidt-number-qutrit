module

public import Qutrit.Reflect
public import Qutrit.Local

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

/-- The last endpoint belongs to interval seven. All other seams use the right interval. -/
def intervalOf (i : ℕ) := min (i / 8) 7
def indexOf (i : ℕ) := i - 8 * intervalOf i

theorem transform_index (f : ℕ → Seven) (a r : ℕ) (ha : a < 8) (hr : r < 9) :
    transform f a r = transform f (intervalOf (8*a+r)) (indexOf (8*a+r)) := by
  unfold indexOf intervalOf
  by_cases h : r = 8 ∧ a < 7
  · rw [show min ((8*a+r)/8) 7 = a+1 by omega, show 8*a+r-8*(a+1) = 0 by omega, h.1]
    exact transform_seam f a
  · rw [show min ((8*a+r)/8) 7 = a by omega, show 8*a+r-8*a = r by omega]

def reducedNet (i j : ℕ) : Seven :=
  net gramCoeff (intervalOf i) (intervalOf j) (indexOf i) (indexOf j)

theorem reduce_indices (a b r s : ℕ) (ha : a < 8) (hb : b < 8) (hr : r < 9) (hs : s < 9) :
    net gramCoeff a b r s = reducedNet (8*a+r) (8*b+s) := by
  unfold reducedNet net
  rw [transform_index _ b s hb hs]
  exact congrArg (fun f => transform f (intervalOf (8*b+s)) (indexOf (8*b+s)))
    (funext fun _ => transform_index _ a r ha hr)

theorem reduced_local
    (h : ∀ j : ℕ, 0 < j → j ≤ 64 → ∀ i ≤ j, (reducedNet i j).PosDef) :
    ExactCell := by
  have upper (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 64) : (reducedNet i j).PosDef := by
    by_cases hz : j = 0
    · rw [show i = 0 by omega, hz]
      exact net_origin
    exact h j (by omega) hj i hi
  apply exact_cell_of_net
  intro a ha b hb r hr s hs
  rcases le_total (8*a+r) (8*b+s) with e|e
  · rw [reduce_indices a b r s ha hb hr hs]
    exact upper _ _ e (by omega)
  · rw [reflect_net, reduce_indices b a s r hb ha hs hr]
    exact (upper _ _ e (by omega)).submatrix reflect_inj

theorem reduced_count : (∑ j ∈ range 65, (if 0 < j then j+1 else 0)) = 2144 := by
  decide

end Qutrit
