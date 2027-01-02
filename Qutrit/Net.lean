module

public import Qutrit.Bernstein

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

abbrev Seven := Matrix (Fin 7) (Fin 7) ℂ

def evalAxis (f : ℕ → Seven) (x : ℝ) := ∑ i ∈ range 9, x^i • f i

def transform (f : ℕ → Seven) (a r : ℕ) :=
  ∑ i ∈ range 9, (conversion a r i : ℝ) • f i

theorem bernstein_axis (f : ℕ → Seven) (a : ℕ) (u : ℝ) :
    ∑ r ∈ range 9, beta u r • transform f a r =
      ((8:ℝ)^8*280) • evalAxis f ((a+u)/8) := by
  simp only [transform, evalAxis, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← Finset.sum_smul, conversion_exact a i (by have := mem_range.mp hi; omega)]

theorem subdivision (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ a : ℕ, a < 8 ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ x = (a+u)/8 := by
  rcases hx'.eq_or_lt with h|h
  · exact ⟨7,by decide,1,zero_le_one,le_rfl,by rw [h]; norm_num⟩
  let n := ⌊8*x⌋₊
  have hn : (n : ℝ) ≤ 8*x := Nat.floor_le (by positivity)
  have hn' : 8*x < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have h8 : (n:ℝ) < 8 := by linarith
  exact ⟨n,by exact_mod_cast h8,8*x-n,by linarith,by linarith,by ring⟩

theorem axis_positive (f : ℕ → Seven)
    (h : ∀ a < 8, ∀ r < 9, (transform f a r).PosDef)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : (evalAxis f x).PosDef := by
  obtain ⟨a,ha,u,hu,hu',rfl⟩ := subdivision x hx hx'
  have he : ∃ r ∈ range 9, 0 < beta u r := by
    by_contra! hn
    have hh := sum_nonpos hn
    rw [beta_sum] at hh
    norm_num at hh
  obtain ⟨r,hr,hp⟩ := he
  have hb : (∑ j ∈ range 9, beta u j • transform f a j).PosDef := by
    rw [← add_sum_erase _ _ hr]
    apply ((h a ha r (mem_range.mp hr)).smul hp).add_posSemidef
    exact posSemidef_sum _ fun j hj =>
      (h a ha j (mem_range.mp (mem_erase.mp hj).2)).posSemidef.smul (beta_nonneg hu hu' j)
  rw [bernstein_axis] at hb
  have hc : 0 < ((8:ℝ)^8 * 280) := by norm_num
  simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using hb.smul (inv_pos.mpr hc)

def net (G : ℕ → ℕ → Seven) (a b r s : ℕ) : Seven :=
  transform (fun j => transform (fun i => G i j) a r) b s

def polynomial (G : ℕ → ℕ → Seven) (x y : ℝ) := evalAxis (fun i => evalAxis (G i) y) x

theorem square_positive (G : ℕ → ℕ → Seven)
    (h : ∀ a < 8, ∀ b < 8, ∀ r < 9, ∀ s < 9, (net G a b r s).PosDef)
    (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (polynomial G x y).PosDef := by
  apply axis_positive _ _ x hx hx'
  intro a ha r hr
  have H := axis_positive (fun j => transform (fun i => G i j) a r)
    (fun b hb s hs => h a ha b hb r hr s hs) y hy hy'
  simp only [evalAxis, transform, Finset.smul_sum, smul_smul] at H ⊢
  rw [sum_comm]
  simpa only [mul_comm] using H

def freeSite : Fin 7 → Point := ![(2,-2),(-2,2),(2,-1),(-1,2),(2,0),(1,1),(0,2)]

set_option maxRecDepth 200000 in
theorem free_order : univ.image freeSite = cell \ triangles := by decide

def coeffStep (d : Point → Fin 7 → ℤ) (s : Point) (k : Fin 7) : ℤ :=
  if s ∈ triangles then -d (s+step 1) k - d (s+step 2) k else d s k

def paths := coeffStep (coeffStep (coeffStep (coeffStep
  (fun s k => if s = freeSite k then 1 else 0))))

def inTri (p : Point) : Bool :=
  decide (-2 ≤ p.1 ∧ p.1 ≤ 1 ∧ -2 ≤ p.2 ∧ p.2 ≤ 1 ∧ -2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 1)

def coeffStepFast (d : Point → Fin 7 → ℤ) (s : Point) (k : Fin 7) : ℤ :=
  if inTri s then -d (s+step 1) k - d (s+step 2) k else d s k

def pathsFast := coeffStepFast (coeffStepFast (coeffStepFast (coeffStepFast
  (fun s k => if s = freeSite k then 1 else 0))))

theorem coeffStep_eq_fast (d : Point → Fin 7 → ℤ) : coeffStep d = coeffStepFast d := by
  funext s k
  simp only [coeffStep, coeffStepFast, mem_triangles_iff, inTri, decide_eq_true_eq]

theorem paths_eq_fast : paths = pathsFast := by
  simp only [paths, pathsFast, coeffStep_eq_fast]

def omegaWeight (s : Point) : ℤ := if s ∈ rim then 100 else if s ∈ inner then -94 else 0

def inCell (s : Point) : Bool :=
  decide (-2 ≤ s.1 ∧ s.1 ≤ 2 ∧ -2 ≤ s.2 ∧ s.2 ≤ 2 ∧ -2 ≤ s.1 + s.2 ∧ s.1 + s.2 ≤ 2)

def inBall1 (s : Point) : Bool :=
  decide (-1 ≤ s.1 ∧ s.1 ≤ 1 ∧ -1 ≤ s.2 ∧ s.2 ≤ 1 ∧ -1 ≤ s.1 + s.2 ∧ s.1 + s.2 ≤ 1)

def omegaWeightFast (s : Point) : ℤ :=
  if inCell s && !inBall1 s then 100 else if inBall1 s && decide (s ≠ (0, 0)) then -94 else 0

theorem omegaWeight_eq_fast : omegaWeight = omegaWeightFast := by
  funext s
  simp only [omegaWeight, omegaWeightFast, rim, inner, mem_sdiff, mem_singleton,
    cell, ball, mem_filter, mem_product, mem_Icc, abs_le, inCell, inBall1,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    ne_eq, Prod.ext_iff]
  split_ifs <;> omega

def gramCoeff (i j : ℕ) : Seven := of fun k l =>
  ∑ t ∈ cell, if freeSite k + freeSite l - (t+t) = ((i:ℤ),(j:ℤ)) then
    ((omegaWeight t * paths t k * paths t l : ℤ) : ℂ) else 0

theorem gram_positive
    (h : ∀ a < 8, ∀ b < 8, ∀ r < 9, ∀ s < 9, (net gramCoeff a b r s).PosDef)
    (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (polynomial gramCoeff x y).PosDef :=
  square_positive gramCoeff h x y hx hx' hy hy'

theorem net_sizes : (8^8 * 280 : ℕ)^2 = 22067638174115430400 ∧
    (8*8*9*9 : ℕ) = 5184 ∧ (5184 * 7 : ℕ) = 36288 := by decide

end Qutrit
