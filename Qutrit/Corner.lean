module

public import Qutrit.Schmidt

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

abbrev Small := Coord (Fin 4)

def z (i : Small) : ℂ :=
  if i = (0,2) then 1 else if i = (1,3) then 1 else 0

theorem z_rank : (rows z).rank = 2 := by
  have hu := (rows z).rank_le_card_of_support_subset {0,1} (by
    intro i hi
    fin_cases i
    · simp
    · simp
    · exact (hi (by funext j; simp [rows, row, z])).elim)
  let a : Fin 2 → Row := ![0,1]
  let b : Fin 2 → Fin 4 := ![2,3]
  have he : (rows z).submatrix a b = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [a,b,rows,z,one_apply]
  have hl := (rows z).rank_submatrix_le a b
  rw [he, rank_one, Fintype.card_fin] at hl
  exact le_antisymm (hu.trans (by decide)) hl

def corner (X : Matrix Row Row ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2*X.trace, -2*X 0 1; -2*X 1 0, X.trace]

def fromMap : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j => corner (of fun k l => if k.val = i.val ∧ l.val = j.val then 1 else 0) i j

def displayed : Matrix (Fin 2) (Fin 2) ℂ := !![2,-2; -2,1]

theorem corner_test : fromMap = displayed ∧ displayed.det = -2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [fromMap, displayed, corner, Matrix.trace, Row, Fin.sum_univ_three]
    all_goals decide
  · norm_num [displayed, det_fin_two]

def selected : Fin 2 → Small := ![(0,2),(1,3)]

theorem corner_value (A : Matrix Small Small ℂ)
    (h : A.submatrix selected selected = displayed) :
    quad A z = -1 := by
  have he (i j : Fin 2) : A (selected i) (selected j) = displayed i j :=
    congrArg (fun B => B i j) h
  have h00 := he 0 0
  have h01 := he 0 1
  have h10 := he 1 0
  have h11 := he 1 1
  norm_num [selected,displayed] at h00 h01 h10 h11
  norm_num [quad,dotProduct,mulVec,Fintype.sum_prod_type,Row,Fin.sum_univ_three,
    Fin.sum_univ_four,z,h00,h01,h10,h11]

end Qutrit
