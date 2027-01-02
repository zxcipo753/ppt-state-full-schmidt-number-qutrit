module

public import Qutrit.Geometry
public import Qutrit.Repair

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def T0 : ℝ := 10^26
def eta : ℝ := 1/10^12
def delta : ℝ := 1/10000
def penalty : ℝ := 10^15

theorem T_gt : 1 < T0 := by norm_num [T0]
theorem T_pos : 0 < T0 := zero_lt_one.trans T_gt
theorem eta_pos : 0 < eta := by norm_num [eta]
theorem eta_lt : eta < 1 := by norm_num [eta]
theorem boost_gap : 1 < T0 * eta^2 := by norm_num [T0, eta]

def cut (b : Row → ℂ) (i : Row) : ℂ := if ‖b i‖ < eta then 0 else b i

theorem cut_unit {b : Row → ℂ} (hb : unitRow b) : unitRow (cut b) := by
  obtain ⟨j,hj⟩ := hb.2
  have he : ¬ ‖b j‖ < eta := by rw [hj]; exact eta_lt.not_gt
  refine ⟨fun i => ?_, j, by unfold cut; split; contradiction; exact hj⟩
  unfold cut
  split
  · simp
  · exact hb.1 i

theorem retained {b : Row → ℂ} {j : Row} (hj : cut b j ≠ 0) : eta ≤ ‖b j‖ := by
  by_contra! h
  exact hj (by simp [cut,h])

variable (ξ : Row → ℂ)

def raw (c : Point) (i : Row) := ‖ξ i‖ * T0 ^ slope c i

def peak (c : Point) := univ.sup' univ_nonempty (raw ξ c)

theorem peak_ge (c : Point) (i : Row) : raw ξ c i ≤ peak ξ c :=
  Finset.le_sup' (raw ξ c) (mem_univ i)

theorem peak_pos (hξ : unitRow ξ) (c : Point) : 0 < peak ξ c := by
  obtain ⟨j, hj⟩ := hξ.2
  exact lt_of_lt_of_le (mul_pos (by rw [hj]; norm_num) (zpow_pos T_pos _)) (peak_ge ξ c j)

def adjusted (c : Point) (i : Row) : ℂ :=
  ξ i * (↑(T0 ^ slope c i : ℝ) : ℂ) / ↑(peak ξ c)

theorem adjusted_norm (hξ : unitRow ξ) (c : Point) (i : Row) :
    ‖adjusted ξ c i‖ = raw ξ c i / peak ξ c := by
  rw [adjusted, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (peak_pos ξ hξ c).le, Real.norm_of_nonneg (zpow_pos T_pos _).le]
  rfl

theorem adjusted_unit (hξ : unitRow ξ) (c : Point) : unitRow (adjusted ξ c) := by
  have h := peak_pos ξ hξ c
  obtain ⟨j, _, hj⟩ := exists_max_image univ (raw ξ c) univ_nonempty
  refine ⟨fun i => ?_, j, ?_⟩
  · rw [adjusted_norm ξ hξ, div_le_one h]
    exact peak_ge ξ c i
  · have he : peak ξ c = raw ξ c j := le_antisymm (Finset.sup'_le _ _ hj) (peak_ge ξ c j)
    rw [adjusted_norm ξ hξ, ← he, div_self h.ne']

def used (c : Point) := active (cut (adjusted ξ c))

theorem raw_boost (c d : Point) (j i : Row)
    (h : slope d j + slope c i = slope c j + slope d i + 1) :
    raw ξ d j * raw ξ c i = T0 * raw ξ c j * raw ξ d i := by
  have he : T0 ^ slope d j * T0 ^ slope c i =
      T0 ^ slope c j * T0 ^ slope d i * T0 := by
    rw [← zpow_add₀ T_pos.ne', h, zpow_add₀ T_pos.ne', zpow_add₀ T_pos.ne', zpow_one]
  unfold raw
  convert congrArg (fun r : ℝ => ‖ξ j‖ * ‖ξ i‖ * r) he using 1 <;> ring

theorem cannot_share (hξ : unitRow ξ) (c d u v : Point) (h : contact c d u)
    (hc : u ∈ used ξ c) (hd : v ∈ used ξ d) : False := by
  obtain ⟨j, hj, boost⟩ := h
  have h1 := retained ((mem_filter.mp hc).2.2 j hj)
  obtain ⟨k,l,ne,hk,hl⟩ := (mem_filter.mp hd).2.1
  have hw : ∃ i, i ≠ j ∧ eta ≤ ‖adjusted ξ d i‖ := by
    by_cases he : k = j
    · exact ⟨l, he ▸ ne.symm, retained hl⟩
    · exact ⟨k, he, retained hk⟩
  obtain ⟨i, hi, h2⟩ := hw
  rw [adjusted_norm ξ hξ, le_div_iff₀ (peak_pos ξ hξ c)] at h1
  rw [adjusted_norm ξ hξ, le_div_iff₀ (peak_pos ξ hξ d)] at h2
  have pc := peak_pos ξ hξ c
  have pd := peak_pos ξ hξ d
  have ep := eta_pos
  have hu := mul_le_mul (peak_ge ξ d j) (peak_ge ξ c i)
    (mul_nonneg (norm_nonneg _) (zpow_pos T_pos _).le) pd.le
  rw [raw_boost ξ c d j i (boost i hi), mul_assoc] at hu
  have hlo := mul_le_mul h1 h2 (mul_pos ep pd).le ((mul_pos ep pc).le.trans h1)
  have hx := (mul_le_mul_of_nonneg_left hlo T_pos.le).trans hu
  nlinarith only [hx, mul_lt_mul_of_pos_right boost_gap (mul_pos pc pd)]

theorem used_disjoint (hξ : unitRow ξ) :
    (cells : Set Point).PairwiseDisjoint (fun c => translate c (used ξ c)) := by
  intro c _ d _ ne
  apply Finset.disjoint_left.mpr
  intro s hs ht
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
  obtain ⟨v, hv, e⟩ := mem_image.mp ht
  have hh (b t) (h : t ∈ used ξ b) := geometry_small.2.1 (active_subset _ h)
  rcases shared_side c d u v (hh c u hu) (hh d v hv) e.symm ne with h | h
  · exact cannot_share ξ hξ c d u v h hu hv
  · exact cannot_share ξ hξ d c v u h hv hu

end Qutrit
