module

public import Qutrit.Kernel

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def reflectIndex : Fin 7 → Fin 7 := ![1,0,3,2,6,5,4]

theorem reflect_inj : Function.Injective reflectIndex := by
  have h : ∀ i, reflectIndex (reflectIndex i) = i := by decide
  exact Function.LeftInverse.injective h

set_option maxRecDepth 200000 in
theorem reflect_coeff (i j : ℕ) (k l : Fin 7) :
    gramCoeff i j k l = gramCoeff j i (reflectIndex k) (reflectIndex l) := by
  have ht : cell.image Prod.swap = cell := by decide
  have hp : ∀ t ∈ cell, ∀ m, paths t.swap (reflectIndex m) = paths t m := by
    rw [paths_eq_fast]; decide
  have hw : ∀ t ∈ cell, omegaWeight t.swap = omegaWeight t := by
    rw [omegaWeight_eq_fast]; decide
  have hf : ∀ m, freeSite (reflectIndex m) = (freeSite m).swap := by decide
  simp only [gramCoeff, of_apply]
  conv_rhs => rw [← ht, sum_image Prod.swap_injective.injOn]
  apply sum_congr rfl
  intro t h
  rw [hp t h, hp t h, hw t h, hf, hf]
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_swap, Prod.snd_swap, and_comm]

theorem reflect_net (a b r s : ℕ) :
    net gramCoeff a b r s = (net gramCoeff b a s r).submatrix reflectIndex reflectIndex := by
  ext k l : 1
  simp only [net, transform, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [reflect_coeff i j k l, mul_comm]

theorem transform_seam (f : ℕ → Seven) (a : ℕ) :
    transform f a 8 = transform f (a+1) 0 := by
  have h := bernstein_axis f a 1
  have g := bernstein_axis f (a+1) 0
  rw [sum_eq_single_of_mem 8 (by decide)] at h
  · rw [sum_eq_single_of_mem 0 (by decide)] at g
    · simpa [beta] using h.trans (by simpa [beta] using g.symm)
    · intro r _ hr
      simp [beta, zero_pow hr]
  · intro r hr ne
    have hr' : 8-r ≠ 0 := by have := mem_range.mp hr; omega
    simp [beta, zero_pow hr']

theorem transform_origin (f : ℕ → Seven) :
    transform f 0 0 = ((8:ℝ)^8*280) • f 0 := by
  have h := bernstein_axis f 0 0
  rw [sum_eq_single_of_mem 0 (by decide)] at h
  · simp [beta, evalAxis] at h
    rw [sum_eq_single_of_mem 0 (by decide)] at h
    · simpa using h
    · intro r _ hr
      simp [zero_pow hr]
  · intro r _ hr
    simp [beta, zero_pow hr]

theorem gram_origin : gramCoeff 0 0 = (100:ℝ) • (1 : Seven) := by
  have hc : ∀ k, freeSite k ∈ cell := by decide
  have hw : ∀ k, omegaWeight (freeSite k) = 100 := by
    rw [omegaWeight_eq_fast]; decide
  ext k l : 1
  rw [gramCoeff, of_apply, sum_eq_single_of_mem (freeSite k) (hc k)]
  · by_cases he : k = l
    · subst l
      simp [path_free, hw, show ((0,0) : Point) = 0 by rfl]
    · simp [path_free, he]
  · intro t ht ne
    by_cases hk : paths t k = 0
    · simp [hk]
    by_cases hl : paths t l = 0
    · simp [hl]
    have h1 := path_support t ht k hk
    have h2 := path_support t ht l hl
    split
    · rename_i he
      simp only [ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Nat.cast_zero] at he ne
      omega
    · rfl

theorem net_origin : (net gramCoeff 0 0 0 0).PosDef := by
  rw [net, transform_origin, transform_origin, gram_origin]
  exact ((PosDef.one.smul (by norm_num : (0:ℝ) < 100)).smul
    (by norm_num : 0 < (8:ℝ)^8*280)).smul (by norm_num : 0 < (8:ℝ)^8*280)

end Qutrit
