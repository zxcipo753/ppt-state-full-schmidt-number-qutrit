module

public import Qutrit.Boost

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def A0 := delta/2 - 127*(400*eta + 80000*eta^2)
def B0 : ℝ := 127*200
def C0 := penalty/2 - 127*80000
def maxWeight : ℝ := 10^4368

theorem residual_constants :
    4/10^5 < A0 ∧ B0 = 25400 ∧ 4*10^14 < C0 ∧ B0^2 < A0*C0 := by
  norm_num [A0,B0,C0,delta,eta,penalty]

theorem residual_positive (Y E : ℝ) :
    0 ≤ A0*Y^2 - 2*B0*Y*E + C0*E^2 := by
  obtain ⟨ha,_,_,hd⟩ := residual_constants
  have hp : 0 < A0 := by linarith
  apply nonneg_of_mul_nonneg_right _ hp
  nlinarith only [sq_nonneg (A0*Y-B0*E), mul_nonneg (sub_nonneg.mpr hd.le) (sq_nonneg E)]

theorem absorb (Y E : ℝ) :
    delta/2*Y^2 + penalty/2*E^2 ≤
      -(127*loss Y (2*E + 2*eta*Y)) + delta*Y^2 + penalty*E^2 := by
  have h := residual_positive Y E
  unfold A0 B0 C0 at h
  unfold loss
  nlinarith only [h, sq_nonneg (E-eta*Y)]

theorem numerical_margin {Y E X Q M : ℝ} (hm : 1 ≤ M)
    (hx : X ≤ 3*M*Y^2 + E^2)
    (hq : -(127*loss Y (2*E + 2*eta*Y)) + delta*Y^2 + penalty*E^2 ≤ Q) :
    X / (60000*M) ≤ Q := by
  refine le_trans ?_ ((absorb Y E).trans hq)
  rw [div_le_iff₀ (by linarith : 0 < 60000*M)]
  unfold delta penalty
  nlinarith only [hx, mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg E), sq_nonneg E]

theorem scale_limit {n : ℕ} (hn : n ≤ 84) : (T0 ^ n)^2 ≤ maxWeight := by
  refine (pow_le_pow_left₀ (pow_pos T_pos n).le (pow_le_pow_right₀ T_gt.le hn) 2).trans ?_
  rw [T0, ← pow_mul, ← pow_mul]
  exact le_rfl

theorem maxWeight_ge : 1 ≤ maxWeight := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10)

theorem exact_total :
    (714 : ℝ) - 94/100*762 + delta*1603 = -21197/10000 := by norm_num [delta]

theorem block_totals :
    (78 + 2*78 + 3*762 + 3*684 : ℕ) = 4572 ∧
    (78 + 4*78 + 9*762 + 9*684 : ℕ) = 13404 ∧
    (78 + 78 + 762 + 2*684 : ℕ) = 2286 ∧
    (127 + 762 + 714 : ℕ) = 1603 ∧ 127*12 = (1524 : ℕ) := by decide

theorem weight_signs :
    0 < delta ∧ -94/100 + delta < 0 ∧ 0 < 1 + delta ∧ 0 < penalty := by
  norm_num [delta, penalty]

end Qutrit
