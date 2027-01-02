module
public import Qutrit.Pivots

@[expose] public section
noncomputable section
namespace Qutrit
open Matrix Finset
open scoped ComplexOrder

def sectionMatrix (n : ℕ) (A : Table) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j => (A i j : ℂ)

def symOn (n : ℕ) (A : Table) : Prop := ∀ i j : Fin n, A i j = A j i

theorem sym_eliminate {n : ℕ} {A : Table} (h : symOn (n+1) A) :
    symOn n (eliminate A) := by
  intro i j
  have hh := h i.succ j.succ
  have hi := h i.succ 0
  have hj := h j.succ 0
  simp only [Fin.val_succ, Fin.val_zero] at hh hi hj
  rw [eliminate, eliminate, hh, hi, hj, mul_comm (A 0 (i.val+1))]

/-- Completing one square. No division is used in the integer recursion. -/
theorem complete_square {n : ℕ} {A : Table} (h : symOn (n+1) A) (x : Fin (n+1) → ℂ) :
    (A 0 0 : ℂ) * (star x ⬝ᵥ sectionMatrix (n+1) A *ᵥ x) =
      let t := fun i : Fin n => x i.succ
      let z := (A 0 0 : ℂ) * x 0 + ∑ i : Fin n, (A 0 (i.val+1) : ℂ) * t i
      star z * z + star t ⬝ᵥ sectionMatrix n (eliminate A) *ᵥ t := by
  let p : ℂ := A 0 0
  let b (i : Fin n) : ℂ := A 0 (i.val+1)
  let c (i j : Fin n) : ℂ := A (i.val+1) (j.val+1)
  let t (i : Fin n) := x i.succ
  let u := ∑ i, b i * t i
  let q := ∑ i, star (t i) * ∑ j, c i j * t j
  have hb (i : Fin n) : (A (i.val+1) 0 : ℂ) = b i := by
    exact congrArg Int.cast (h i.succ 0)
  have hs : star u = ∑ i, star (t i) * b i := by simp [u,b,star_sum,mul_comm]
  have e : star x ⬝ᵥ sectionMatrix (n+1) A *ᵥ x =
      star (x 0) * (p * x 0 + u) + (star u * x 0 + q) := by
    simp only [dotProduct, mulVec, sectionMatrix, of_apply, Pi.star_apply, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, hb, hs, q, sum_mul, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by dsimp [c,t]; ring
  have f : star t ⬝ᵥ sectionMatrix n (eliminate A) *ᵥ t = p*q - star u*u := by
    rw [hs, sum_mul]
    unfold q
    rw [Finset.mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.star_apply, mulVec, dotProduct, sectionMatrix, of_apply, eliminate,
      Int.cast_sub, Int.cast_mul, hb, u, Finset.mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by dsimp [p,b,c]; ring
  change p * _ = star (p * x 0 + u) * (p * x 0 + u) +
    star t ⬝ᵥ sectionMatrix n (eliminate A) *ᵥ t
  rw [e, f, star_add, star_mul, show star p = p by simp [p]]
  ring

theorem pivots_sound (n : ℕ) (A : Table) (hs : symOn n A) (hc : pivots n A = true) :
    (sectionMatrix n A).PosDef := by
  induction n generalizing A with
  | zero =>
    exact posDef_iff_dotProduct_mulVec.mpr ⟨by ext i; exact Fin.elim0 i,
      fun x hx => (hx (Subsingleton.elim x 0)).elim⟩
  | succ n ih =>
    simp only [pivots, Bool.and_eq_true, decide_eq_true_eq] at hc
    have ht := ih _ (sym_eliminate hs) hc.2
    have hp : (0:ℂ) < A 0 0 := by exact_mod_cast hc.1
    refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · ext i j
      simp [sectionMatrix, hs j i]
    intro x hx
    let t := fun i : Fin n => x i.succ
    apply pos_of_mul_pos_right _ hp.le
    rw [complete_square hs]
    dsimp only
    by_cases he : t = 0
    · have hx0 : x 0 ≠ 0 := by
        intro hz
        exact hx (funext fun i => Fin.cases hz (fun j => congrFun he j) i)
      change 0 < star ((A 0 0 : ℂ) * x 0 + ∑ i : Fin n, (A 0 (i.val+1) : ℂ) * t i) *
        ((A 0 0 : ℂ) * x 0 + ∑ i : Fin n, (A 0 (i.val+1) : ℂ) * t i) +
        star t ⬝ᵥ sectionMatrix n (eliminate A) *ᵥ t
      rw [he]
      simpa using star_mul_self_pos (isRegular_iff_ne_zero.mpr (mul_ne_zero hp.ne' hx0))
    exact add_pos_of_nonneg_of_pos (star_mul_self_nonneg _) (ht.dotProduct_mulVec_pos he)

end Qutrit
