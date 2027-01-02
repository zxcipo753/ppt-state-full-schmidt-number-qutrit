module

public import Qutrit.Reduced

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

abbrev Table := ℕ → ℕ → ℤ

/-- Keep the positive factor of the pivot instead of dividing it out. -/
def eliminate (A : Table) : Table := fun i j =>
  A 0 0 * A (i+1) (j+1) - A (i+1) 0 * A 0 (j+1)

def pivots : ℕ → Table → Bool
  | 0, _ => true
  | n+1, A => decide (0 < A 0 0) && pivots n (eliminate A)

def sitesList : List Point :=
  [(-2,0),(-2,1),(-2,2),(-1,-1),(-1,0),(-1,1),(-1,2),(0,-2),(0,-1),
    (0,0),(0,1),(0,2),(1,-2),(1,-1),(1,0),(1,1),(2,-2),(2,-1),(2,0)]

def term (k l : Fin 7) (t : Point) : ℕ × ℕ × ℤ :=
  let d := freeSite k + freeSite l - (t+t)
  (d.1.toNat, d.2.toNat, omegaWeight t * paths t k * paths t l)

def supportList (k l : Fin 7) :=
  (sitesList.map (term k l)).filter (fun z => z.2.2 != 0)

def coeffAt (x : ℕ) := conversion (intervalOf x) (indexOf x)

def entryAt (x y : ℕ) (k l : Fin 7) : ℤ :=
  ((supportList k l).map (fun z => (coeffAt x z.1 : ℤ) * coeffAt y z.2.1 * z.2.2)).sum

end Qutrit
