module

public import Qutrit.Boost

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

variable {P : Type} (p : P → Point)

def covers : Prop := ∀ t ∈ columns, ∃ q, p q = t

def extend (y : Sites p → ℂ) (s : Point) :=
  open Classical in if h : s ∈ Sites p then y ⟨s,h⟩ else 0

theorem extend_at (y : Sites p → ℂ) (s : Sites p) : extend p y s.val = y s := by
  simp [extend, s.property]

theorem extended_coord (y : Sites p → ℂ) (i : Coord P) :
    extend p y (site p i) = y (group p i) := extend_at p y (group p i)

def restrictCell (y : Sites p → ℂ) (c t : Point) := extend p y (center c + t)

theorem translate_mass (c : Point) (A : Finset Point) (y : Sites p → ℂ) :
    patchMass A (restrictCell p y c) = patchMass (translate c A) (extend p y) := by
  rw [patchMass, patchMass, translate, sum_image]
  · rfl
  · exact fun _ _ _ _ h => add_left_cancel h

theorem triangle_column (hp : covers p) {c t : Point} (hc : c ∈ cells) (ht : t ∈ triangles) :
    ∃ q, p q = center c + t := by
  apply hp
  rw [columns, mem_biUnion]
  refine ⟨c, hc, ?_⟩
  rw [translate, mem_image]
  exact ⟨t, ht, rfl⟩

set_option maxRecDepth 200000 in
theorem cell_cover : cell ⊆ triangles.biUnion (fun t => univ.image (fun i => t + step i)) := by
  decide

theorem translated_sites (hp : covers p) (c : Point) (hc : c ∈ cells) :
    (translate c cell : Set Point) ⊆ Sites p := by
  intro s hs
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp (cell_cover ht)
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  obtain ⟨q,hq⟩ := triangle_column p hp hc hu
  exact ⟨(i,q), by simp [site, hq, add_assoc]⟩

variable [Fintype P]

def V := incidence (group p) (amp p height T0)
def coeff (x : Coord P → ℂ) := dual (group p) (amp p height T0) *ᵥ x
def errorVec [DecidableEq P] (x : Coord P → ℂ) :=
  residual (group p) (amp p height T0) *ᵥ x

theorem patch_control (hp : covers p) (y : Sites p → ℂ) (c : Point) (hc : c ∈ cells) :
    patchMass cell (restrictCell p y c) ≤ size y ^ 2 := by
  classical
  rw [translate_mass, size_sq, patchMass, energy]
  have hm := translated_sites p hp c hc
  let f : Sites p → Point := Subtype.val
  have hi : Function.Injective f := Subtype.val_injective
  have hs : translate c cell ⊆ univ.image f := fun s h =>
    mem_image.mpr ⟨⟨s,hm h⟩, mem_univ _, rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [sum_image hi.injOn]
  exact le_of_eq (sum_congr rfl fun s _ => by rw [show f s = s.val from rfl, extend_at])

theorem row_error (D : Coord P → ℂ) {ξ : Row → ℂ} (hξ : unitRow ξ) (q : P) :
    ‖∑ i, ξ i * D (i,q)‖ ≤ 2 * size D := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖ξ i‖) (fun i => ‖D (i,q)‖)
  have h2 : (∑ i, ‖ξ i‖^2) ≤ 3 := by
    have he := sum_le_card_nsmul univ (fun i => ‖ξ i‖^2) 1 (fun i _ =>
      pow_le_one₀ (norm_nonneg _) (hξ.1 i))
    simpa [Row] using he
  have h3 : (∑ i, ‖D (i,q)‖^2) ≤ energy D := by
    unfold energy
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun i _ =>
      single_le_sum (f := fun j => ‖D (i,j)‖^2) (fun _ _ => sq_nonneg _) (mem_univ q)
  have h4 := h1.trans (mul_le_mul h2 h3 (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  nlinarith [size_sq D, size_nonneg D]

variable (ξ : Row → ℂ)

def divisor (c t : Point) := T0 ^ plane c (center c + t) * peak ξ c

omit [Fintype P] in
theorem scale_amp {c t : Point} (hc : c ∈ cells) (ht : t ∈ triangles) (q : P)
    (hq : p q = center c + t) (i : Row) :
    amp p height T0 (i,q) = T0 ^ plane c (center c + t) * T0 ^ slope c i := by
  simp only [amp, site, hq]
  rw [← zpow_natCast, triangle_height c t hc ht, zpow_add₀ T_pos.ne']

theorem divisor_ge (hξ : unitRow ξ) {c t : Point} (hc : c ∈ cells) (ht : t ∈ triangles) :
    1 ≤ divisor ξ c t := by
  obtain ⟨j,hj⟩ := hξ.2
  have hh := peak_ge ξ c j
  rw [raw, hj, one_mul] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh
    (zpow_pos T_pos (plane c (center c + t))).le)
  rw [← zpow_add₀ T_pos.ne', ← triangle_height c t hc ht, zpow_natCast]
  exact one_le_pow₀ T_gt.le

variable [DecidableEq P] (x : Coord P → ℂ)

theorem error_entry (i : Coord P) :
    errorVec p x i = x i - amp p height T0 i * coeff p x (group p i) := by
  rw [errorVec, residual, sub_mulVec, one_mulVec, ← mulVec_mulVec, Pi.sub_apply, incidence_action]
  rfl

theorem scaled_relation (hξ : unitRow ξ) (hx : ∀ q, ∑ i, ξ i * x (i,q) = 0)
    {c t : Point} (hc : c ∈ cells) (ht : t ∈ triangles) (q : P) (hq : p q = center c + t) :
    (divisor ξ c t : ℂ) * relation (adjusted ξ c) (restrictCell p (coeff p x) c) t =
      -(∑ i, ξ i * errorVec p x (i,q)) := by
  rw [← zero_sub, ← hx q, ← sum_sub_distrib, relation, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have h : center c + (t + step i) = site p (i,q) := by simp [site, hq, add_assoc]
  have hm : (peak ξ c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (peak_pos ξ hξ c).ne'
  rw [restrictCell, h, extended_coord, error_entry, scale_amp p hc ht q hq i, divisor,
    adjusted, Complex.ofReal_mul, Complex.ofReal_mul]
  field_simp
  ring

theorem approximate (hp : covers p) (hξ : unitRow ξ) (hx : ∀ q, ∑ i, ξ i * x (i,q) = 0)
    {c t : Point} (hc : c ∈ cells) (ht : t ∈ triangles) :
    ‖relation (adjusted ξ c) (restrictCell p (coeff p x) c) t‖ ≤ 2 * size (errorVec p x) := by
  obtain ⟨q,hq⟩ := triangle_column p hp hc ht
  have hd := divisor_ge ξ hξ hc ht
  have he := congrArg norm (scaled_relation p ξ x hξ hx hc ht q hq)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_neg] at he
  exact (le_mul_of_one_le_left (norm_nonneg _) hd).trans (he.trans_le (row_error _ hξ q))

end Qutrit
