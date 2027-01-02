module

public import Qutrit.Hexagon
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def beta (u : ℝ) (r : ℕ) := u^r * (1-u)^(8-r) * (Nat.choose 8 r : ℝ)

theorem beta_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (r : ℕ) : 0 ≤ beta u r := by
  have := sub_nonneg.mpr hu'
  unfold beta
  positivity

theorem beta_sum (u : ℝ) : ∑ r ∈ range 9, beta u r = 1 := by
  unfold beta
  rw [← add_pow u (1-u) 8]
  ring

theorem beta_moment (u : ℝ) (k : ℕ) (hk : k ≤ 8) :
    ∑ r ∈ range 9, beta u r * (r.choose k : ℝ) = u^k * (Nat.choose 8 k : ℝ) := by
  let f := fun r => beta u r * (r.choose k : ℝ)
  have h0 : ∑ r ∈ range k, f r = 0 := sum_eq_zero fun r hr => by
    simp [f, Nat.choose_eq_zero_of_lt (mem_range.mp hr)]
  have he := sum_range_add f k (8-k+1)
  rw [show k + (8-k+1) = 9 by omega, h0, zero_add] at he
  rw [he]
  have h1 : (u+(1-u))^(8-k) = 1 := by simp
  calc
    _ = u^k * (Nat.choose 8 k : ℝ) * (u+(1-u))^(8-k) := by
      rw [add_pow, Finset.mul_sum]
      apply sum_congr rfl
      intro r _
      have hh := Nat.choose_mul (n := 8) (show k ≤ k+r by omega)
      rw [Nat.add_sub_cancel_left] at hh
      simp only [f, beta, pow_add, show 8-(k+r) = 8-k-r by omega]
      rw [mul_assoc, ← Nat.cast_mul, hh, Nat.cast_mul]
      ring
    _ = _ := by rw [h1,mul_one]

def conversion (a r i : ℕ) : ℕ :=
  8^(8-i) * ∑ k ∈ range (i+1), i.choose k * a^(i-k) * r.choose k * (280 / Nat.choose 8 k)

theorem scale_divisible (k : ℕ) (hk : k ≤ 8) : Nat.choose 8 k ∣ 280 := by
  interval_cases k <;> decide

theorem conversion_exact (a i : ℕ) (hi : i ≤ 8) (u : ℝ) :
    ∑ r ∈ range 9, beta u r * (conversion a r i : ℝ) =
      (8^8 * 280) * (((a : ℝ)+u)/8)^i := by
  have he (r : ℕ) : beta u r * (conversion a r i : ℝ) =
      ∑ k ∈ range (i+1), (8:ℝ)^(8-i) * (i.choose k : ℝ) * (a:ℝ)^(i-k) *
        (↑(280 / Nat.choose 8 k : ℕ) : ℝ) * (beta u r * (r.choose k : ℝ)) := by
    simp only [conversion, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum,
      Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = (8:ℝ)^(8-i) * 280 * (u + (a:ℝ))^i := by
      rw [add_pow, Finset.mul_sum]
      apply sum_congr rfl
      intro k hk
      have hk' : k ≤ 8 := by have := mem_range.mp hk; omega
      rw [← Finset.mul_sum, beta_moment u k hk']
      have h : (↑(280 / Nat.choose 8 k : ℕ) : ℝ) * (Nat.choose 8 k : ℝ) = 280 := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel (scale_divisible _ hk')]
        norm_num
      linear_combination 8^(8-i) * (i.choose k : ℝ) * (a:ℝ)^(i-k) * u^k * h
    _ = _ := by
      have hp : (8:ℝ)^(8-i)*8^i = 8^8 := by rw [← pow_add, Nat.sub_add_cancel hi]
      rw [div_pow]
      field_simp
      rw [add_comm u, ← hp]
      ring

end Qutrit
