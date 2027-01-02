module
public import Qutrit.Batch
public import Qutrit.Elimination

@[expose] public section
noncomputable section
namespace Qutrit
open Finset Matrix
open scoped ComplexOrder

def valueOf (a : Pair) : ℤ := (a.1 : ℤ) - a.2

theorem diffProd_value (a b c d : Pair) :
    valueOf (diffProd a b c d) = valueOf a * valueOf b - valueOf c * valueOf d := by
  simp [valueOf, diffProd]
  ring

theorem runs_correct (n : ℕ) (A : Array2) (B : Table)
    (h : ∀ i j : Fin n, valueOf (A i j) = B i j) (hr : runs n A = true) :
    pivots n B = true := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
    simp only [runs, Bool.and_eq_true, Nat.blt_eq] at hr
    rw [pivots, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ih (stepPair A) _ ?_ hr.2⟩
    · have he := h 0 0
      simp only [Fin.val_zero, valueOf] at he
      omega
    · intro i j
      rw [stepPair, diffProd_value, eliminate]
      exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (h 0 0) (h i.succ j.succ))
        (congrArg₂ (· * ·) (h i.succ 0) (h 0 j.succ))

theorem checkRow_pair (n j i : ℕ) (hi : i ≤ n) (h : checkRow n j = true) :
    pivots 7 (fastTable i j) = true := by
  have hp : runs 7 (initial i j) = true := by
    induction n with
    | zero => simpa [checkRow,show i = 0 by omega] using h
    | succ n ih =>
      rw [checkRow, Bool.and_eq_true] at h
      rcases hi.eq_or_lt with e|e
      · exact e.symm ▸ h.1
      exact ih (by omega) h.2
  apply runs_correct _ _ _ _ hp
  intro k l
  simp only [initial,valueOf]
  omega

set_option maxRecDepth 200000 in
theorem term_bounds : ∀ k l : Fin 7, ∀ z ∈ supportList k l, z.1 < 9 ∧ z.2.1 < 9 := by
  simp only [supportList]
  decide

theorem fast_correct {x y : ℕ} (hx : x ≤ 64) (hy : y ≤ 64) (k l : Fin 7) :
    fastTable x y k l = entryAt x y k l := by
  rw [fastTable, termsAt_eq k l, entryAt]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  obtain ⟨h1,h2⟩ := term_bounds k l z hz
  have e₁ := axisTable_eq ⟨x,by omega⟩ ⟨z.1,h1⟩
  have e₂ := axisTable_eq ⟨y,by omega⟩ ⟨z.2.1,h2⟩
  simp only [e₁,e₂]

theorem entry_sym (x y : ℕ) (k l : Fin 7) : entryAt x y k l = entryAt x y l k := by
  have e : term k l = term l k := by
    funext t
    simp only [term, add_comm (freeSite k)]
    rw [mul_right_comm]
  rw [entryAt, entryAt, supportList, supportList, e]

theorem drop_zero_terms (x y : ℕ) (L : List (ℕ × ℕ × ℤ)) :
    ((L.filter fun z => z.2.2 != 0).map
      (fun z => (coeffAt x z.1 : ℤ) * coeffAt y z.2.1 * z.2.2)).sum =
    (L.map (fun z => (coeffAt x z.1 : ℤ) * coeffAt y z.2.1 * z.2.2)).sum := by
  induction L with
  | nil => rfl
  | cons z L ih => by_cases hz : z.2.2 = 0 <;> simp [hz, ih]

theorem entry_sum (x y : ℕ) (k l : Fin 7) :
    entryAt x y k l = ∑ t ∈ cell,
      (coeffAt x (term k l t).1 : ℤ) * coeffAt y (term k l t).2.1 * (term k l t).2.2 := by
  have hc : sitesList.toFinset = cell := by decide
  have hd : sitesList.Nodup := by decide
  rw [entryAt, supportList, drop_zero_terms, List.map_map, ← hc, List.sum_toFinset _ hd]
  rfl

theorem net_term (x y : ℕ) (k l : Fin 7) (t : Point) (ht : t ∈ cell) :
    (∑ j ∈ range 9, ∑ i ∈ range 9, (coeffAt y j : ℂ) * ((coeffAt x i : ℂ) *
      if freeSite k + freeSite l - (t+t) = ((i:ℤ),(j:ℤ)) then
        ((omegaWeight t * paths t k * paths t l : ℤ) : ℂ) else 0)) =
    ((coeffAt x (term k l t).1 : ℤ) * coeffAt y (term k l t).2.1 *
      (term k l t).2.2 : ℤ) := by
  by_cases hk : paths t k = 0
  · simp [term,hk]
  by_cases hl : paths t l = 0
  · simp [term,hl]
  have h1 := path_support t ht k hk
  have h2 := path_support t ht l hl
  generalize hd : freeSite k + freeSite l - (t+t) = d
  have ha : 0 ≤ d.1 ∧ d.1 ≤ 8 ∧ 0 ≤ d.2 ∧ d.2 ≤ 8 := by
    rw [← hd]
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
    omega
  rw [sum_eq_single_of_mem d.2.toNat (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem d.1.toNat (mem_range.mpr (by omega))]
    · simp [term,hd,Int.toNat_of_nonneg ha.1,Int.toNat_of_nonneg ha.2.2.1]
      ring
    · intro i _ hi
      rw [ite_eq_right (show d ≠ ((i:ℤ),(d.2.toNat:ℤ)) from fun e => hi (by have := congrArg Prod.fst e; simp at this; omega)), mul_zero, mul_zero]
  · intro j _ hj
    apply sum_eq_zero
    intro i _
    simp [show d ≠ ((i:ℤ),(j:ℤ)) from fun e => hj (by have := congrArg Prod.snd e; simp at this; omega)]

theorem entry_net (x y : ℕ) (k l : Fin 7) : reducedNet x y k l = (entryAt x y k l : ℂ) := by
  simp only [reducedNet, net, transform, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.ofReal_natCast, gramCoeff, of_apply, Finset.mul_sum, entry_sum, Int.cast_sum]
  conv_lhs =>
    arg 2; ext j; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun t ht => net_term x y k l t ht

theorem row_positive (j : ℕ) (hj : j ≤ 64) (hc : checkRow j j = true) (i : ℕ) (hi : i ≤ j) :
    (reducedNet i j).PosDef := by
  have e := fast_correct (hi.trans hj) hj
  have he : reducedNet i j = sectionMatrix 7 (fastTable i j) := by
    ext k l : 1
    rw [entry_net, sectionMatrix, of_apply, e]
  rw [he]
  exact pivots_sound _ _ (fun k l => by rw [e,e,entry_sym]) (checkRow_pair j j i hi hc)

end Qutrit
