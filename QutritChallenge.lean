module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
noncomputable section
namespace Qutrit
open Matrix Finset
open scoped ComplexOrder

/-- An integer lattice site. -/ abbrev Point := ℤ × ℤ
/-- A qutrit basis index. -/ abbrev Row := Fin 3
/-- A row and a column. -/ abbrev Coord (P : Type) := Row × P
/-- Triangle offsets. -/ def step : Row → Point := ![(0,0), (1,0), (0,1)]
/-- The three signed coordinates whose absolute values define the hexagon. -/
def axis (i : Row) (s : Point) : ℤ := ![-s.1-s.2, s.1, s.2] i
/-- The lattice hexagon of radius r about the origin. -/
def ball (r : ℤ) : Finset Point :=
  ((Icc (-r) r) ×ˢ (Icc (-r) r)).filter fun s => |s.1+s.2| ≤ r
/-- The 19-site hexagon. -/ def cell := ball 2
/-- Internal triangle bases. -/ def triangles := cell.filter fun p => ∀ i : Row, p + step i ∈ cell
/-- The inner ring of six sites. -/ def inner := ball 1 \ {(0,0)}
/-- The outer ring of twelve sites. -/ def rim := cell \ ball 1
/-- With at least two terms, keep rim sites off every zero coefficient’s sides. -/
def active (a : Row → ℂ) : Finset Point :=
  rim.filter fun s =>
    (∃ i j : Row, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0) ∧
    ∀ j : Row, |axis j s| = 2 → a j ≠ 0
/-- The linear combination at the three vertices of a triangle. -/
def relation (a : Row → ℂ) (u : Point → ℂ) (p : Point) := ∑ i, a i * u (p + step i)
/-- The maximum coefficient modulus is one. -/
def unitRow (a : Row → ℂ) : Prop := (∀ i, ‖a i‖ ≤ 1) ∧ ∃ j, ‖a j‖ = 1
/-- The sum of squared moduli over a finite set of sites. -/
def patchMass (A : Finset Point) (u : Point → ℂ) := ∑ s ∈ A, ‖u s‖ ^ 2

/-- The 127 center parameters. -/ def cells := ball 6
/-- Center of a translate. -/ def center (c : Point) : Point := (2*c.1+4*c.2, 2*c.1-2*c.2)
/-- Patch at a center. -/ def translate (c : Point) (A : Finset Point) := A.image (center c + ·)
/-- All translated triangle bases. -/ def columns := cells.biUnion fun c => translate c triangles
/-- Union of the inner rings. -/ def interior := cells.biUnion fun c => translate c inner
/-- Union of the rims. -/ def boundary := cells.biUnion fun c => translate c rim
/-- Plane increments along the steps. -/ def slope (c : Point) : Row → ℤ := ![0, c.1 + c.2, c.1]
/-- The affine height function belonging to one center. -/
def plane (c s : Point) : ℤ :=
  (c.1+c.2)*s.1 + c.1*s.2 - 2*(c.1^2 + c.1*c.2 + c.2^2)
/-- The maximum of the cell planes, including the zero plane. -/
def height (s : Point) : ℕ := cells.sup (fun c => (plane c s).toNat)
/-- On a common side the distinguished slope changes by one more than the others. -/
def signedContact (c d u v : Point) : Prop :=
  ∃ (j : Row) (l : ℤ), axis j u = 2 ∧ axis j v = -2 ∧
    ∀ i : Row, slope d i - slope c i = l + if i = j then 1 else 0

-- Derive the cardinality needed to index the matrices by Fin 1524.

set_option maxRecDepth 200000 in
theorem local_counts : #cell = 19 ∧ #triangles = 12 ∧ #inner = 6 ∧ #rim = 12 := by
  decide

theorem vertex_mem {p : Point} (hp : p ∈ triangles) (i : Row) : p + step i ∈ cell :=
  (mem_filter.mp hp).2 i

set_option maxRecDepth 200000 in
theorem center_count : #cells = 127 := by decide

theorem neighbor_offsets (c d u v : Point) (hu : u ∈ cell) (hv : v ∈ cell)
    (e : center c + u = center d + v) (ne : c ≠ d) :
    d - c = (-1,0) ∨ d - c = (0,1) ∨ d - c = (1,-1) ∨
    c - d = (-1,0) ∨ c - d = (0,1) ∨ c - d = (1,-1) := by
  simp only [cell, ball, mem_filter, mem_product, mem_Icc, abs_le] at hu hv
  simp only [ne_eq, Prod.ext_iff, center, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
  omega

theorem triangle_bounds {u : Point} (hu : u ∈ triangles) :
    -2 ≤ u.1 ∧ u.1 ≤ 1 ∧ -2 ≤ u.2 ∧ u.2 ≤ 1 ∧ -2 ≤ u.1+u.2 ∧ u.1+u.2 ≤ 1 := by
  have h := (mem_filter.mp hu).1
  have hx := vertex_mem hu 1
  have hy := vertex_mem hu 2
  simp [step, cell, ball, abs_le] at h hx hy
  omega

theorem triangle_disjoint (C : Finset Point) :
    (C : Set Point).PairwiseDisjoint (fun c => translate c triangles) := by sorry

theorem union_count (A C : Finset Point)
    (hd : (C : Set Point).PairwiseDisjoint (fun c => translate c A)) :
    #(C.biUnion fun c => translate c A) = #C * #A := by
  have he (c) : #(translate c A) = #A := card_image_of_injective A (add_right_injective _)
  rw [card_biUnion hd]
  simp only [he, sum_const, smul_eq_mul]

theorem column_count : #columns = 1524 := by
  rw [columns, union_count _ _ (triangle_disjoint cells), center_count, local_counts.2.1]

/-- A bijection from a finite ordinal to a set of the same cardinality. -/
def numbering (A : Finset Point) {n : ℕ} (h : #A = n) : Fin n ≃ A :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans h)).symm
/-- The position of a numbered column in the lattice. -/
def grid (h : #columns = 1524) (i : Fin 1524) : Point := numbering columns h i
/-- Indices of the base system. -/ abbrev System := Coord (Fin 1524)
/-- The numbered grid. -/ abbrev positions := grid column_count
/-- Exponential base for site amplitudes. -/ def T0 : ℝ := 10^26
/-- Cutoff for small coefficients. -/ def eta : ℝ := 1/10^12
/-- Positive shift of the site weights. -/ def delta : ℝ := 1/10000
/-- Weight on the orthogonal complement. -/ def penalty : ℝ := 10^15

section
variable {I S : Type} [DecidableEq S] (g : I → S) (a : I → ℝ)
/-- The weighted incidence matrix with a single allowed site per row. -/
def incidence : Matrix I S ℂ := of fun i s => if g i = s then ↑(a i) else 0
variable [Fintype I]
/-- The squared norm of the column at a site. -/
def mass (s : S) : ℝ := ∑ i : I with g i = s, (a i)^2
variable [Fintype S]
/-- The adjoint scaled by inverse column masses, a left inverse for nonzero columns. -/
def dual : Matrix S I ℂ :=
  diagonal (fun s => (mass g a s : ℂ)⁻¹) * (incidence g a)ᴴ
/-- The product of the incidence matrix and its adjoint. -/
def stateOp : Matrix I I ℂ := incidence g a * (incidence g a)ᴴ
end

section
variable {I S : Type} [Fintype I] [Fintype S] [DecidableEq S]
  (g : I → S) (a : I → ℝ) (w : S → ℝ) (μ : ℝ)
/-- The diagonal matrix of real site weights. -/
def weights : Matrix S S ℂ := diagonal fun s => (w s : ℂ)
variable [DecidableEq I]
/-- Identity minus the projection onto the incidence range. -/
def residual : Matrix I I ℂ := 1 - incidence g a * dual g a
/-- The weighted form pulled back by the dual, plus the residual penalty. -/
def witness : Matrix I I ℂ :=
  (dual g a)ᴴ * weights w * dual g a + μ • residual g a
end

section
variable {I S : Type} [Fintype I] [Fintype S]
/-- The squared Euclidean norm, or squared Frobenius norm after reshaping. -/
def energy (x : I → ℂ) : ℝ := ∑ i, ‖x i‖^2
/-- The real part of the complex quadratic form of a matrix. -/
def quad (A : Matrix I I ℂ) (x : I → ℂ) := (star x ⬝ᵥ (A *ᵥ x)).re
/-- The Euclidean norm of a finite vector. -/
def size {K : Type} [Fintype K] (u : K → ℂ) : ℝ := √(energy u)
end

section
variable {P : Type}
/-- Partial transpose on the qutrit indices only. -/
def gamma (A : Matrix (Coord P) (Coord P) ℂ) : Matrix (Coord P) (Coord P) ℂ :=
  of fun i j => A (j.1, i.2) (i.1, j.2)
variable (p : P → Point) (F : Point → ℕ) (T : ℝ)
/-- Vertex at a tensor coordinate. -/ def site (i : Coord P) := p i.2 + step i.1
/-- All vertices reached by the columns. -/ abbrev Sites := Set.range (site p)
/-- A vertex in the range of the site map. -/ def group := Set.rangeFactorization (site p)
/-- Site amplitude. -/ def amp (i : Coord P) := T ^ F (site p i)
variable [Fintype P]
/-- The unnormalized operator built from the weighted lattice incidence matrix. -/
def lattice := stateOp (group p) (amp p F T)
end

section
variable {P S : Type} [Fintype P] [Fintype S]
/-- Reshape a vector as a three-row matrix, preserving all entries. -/
def rows (x : Coord P → ℂ) : Matrix Row P ℂ := of fun i p => x (i,p)
/-- A finite sum of outer products with reshaped ranks at most k. -/
def ensemble (R : Matrix (Coord P) (Coord P) ℂ) (k : ℕ) : Prop :=
  ∃ n : ℕ, ∃ A : Matrix (Coord P) (Fin n) ℂ,
    A * Aᴴ = R ∧ ∀ l, (rows (A.col l)).rank ≤ k
/-- An ensemble of rank bound three exists and none of rank bound two exists. -/
def full (R : Matrix (Coord P) (Coord P) ℂ) : Prop :=
  ensemble R 3 ∧ ¬ ensemble R 2
/-- A positive semidefinite trace-one operator with positive partial transpose. -/
def pptState (R : Matrix (Coord P) (Coord P) ℂ) : Prop :=
  R.PosSemidef ∧ (gamma R).PosSemidef ∧ R.trace = 1
variable [DecidableEq S] (g : Coord P → S) (a : Coord P → ℝ)
/-- The sum of site masses, equal to the trace of the unnormalized operator. -/
def total := ∑ s, mass g a s
/-- The incidence operator scaled by the reciprocal of its trace. -/
def density := (total g a)⁻¹ • stateOp g a
end
/-- Schmidt numbers attained by PPT states on the three by n system. -/
def pptNumbers (n : ℕ) : Set ℕ :=
  {k | ∃ M : Matrix (Coord (Fin n)) (Coord (Fin n)) ℂ, pptState M ∧
    IsLeast {l | ensemble M l} k}

section
variable {P : Type} (p : P → Point)
/-- Extend the site coefficients by zero to the integer lattice. -/
def extend (y : Sites p → ℂ) (s : Point) :=
  open Classical in if h : s ∈ Sites p then y ⟨s,h⟩ else 0
/-- The indicator of a finite region on the sites. -/
def flag (A : Finset Point) (s : Sites p) : ℝ := if s.val ∈ A then 1 else 0
/-- The boundary weight minus 94/100 of the interior weight, shifted by delta. -/
def charge (s : Sites p) : ℝ := flag p boundary s - 94/100 * flag p interior s + delta
variable [Fintype P]
/-- The coefficients obtained by applying the incidence left inverse. -/
def coeff (x : Coord P → ℂ) := dual (group p) (amp p height T0) *ᵥ x
/-- The component orthogonal to the incidence range. -/
def errorVec [DecidableEq P] (x : Coord P → ℂ) :=
  residual (group p) (amp p height T0) *ᵥ x
variable [DecidableEq P]
/-- The witness with the specified lattice amplitudes, charges and penalty. -/
def detector := witness (group p) (amp p height T0) (charge p) penalty
end

section
variable (h : #columns = 1524)
/-- Unnormalized grid operator. -/ def R := lattice (grid h) height T0
/-- Rational witness on the grid. -/ def W := detector (grid h)
/-- Normalized grid state. -/ def rho := density (group (grid h)) (amp (grid h) height T0)
end

/-- Complex linear maps out of the qutrit matrix algebra, with no trace condition. -/
abbrev Channel (P : Type) := Matrix Row Row ℂ →ₗ[ℂ] Matrix P P ℂ
section
variable {P : Type}
/-- Apply a map to each block of a d by d block matrix. -/
def amplify (Φ : Channel P) (d : ℕ) (A : Matrix (Fin d × Row) (Fin d × Row) ℂ) :
    Matrix (Fin d × P) (Fin d × P) ℂ :=
  of fun a b => Φ (of fun i j => A (a.1,i) (b.1,j)) a.2 b.2
/-- Positivity on positive semidefinite inputs at amplification size d. -/
def positiveAt (Φ : Channel P) (d : ℕ) : Prop :=
  ∀ A, A.PosSemidef → (amplify Φ d A).PosSemidef
/-- Complete positivity at every finite amplification size. -/
def cpMap (Φ : Channel P) : Prop := ∀ d, positiveAt Φ d
/-- No sum of a completely positive map and one precomposed with transpose. -/
def indecomposable (Φ : Channel P) : Prop :=
  ¬ ∃ Ψ Θ : Channel P, cpMap Ψ ∧ cpMap Θ ∧ ∀ A, Φ A = Ψ A + Θ Aᵀ
/-- A matrix unit in the qutrit algebra. -/
def unitEntry (i j : Row) : Matrix Row Row ℂ :=
  of fun k l => if i = k ∧ j = l then 1 else 0
/-- The block matrix of the images of the qutrit matrix units. -/
def choi (Φ : Channel P) : Matrix (Coord P) (Coord P) ℂ :=
  of fun a b => Φ (unitEntry a.1 b.1) a.2 b.2
end

/-- Theorem 1. The sharp maximum, the base state and witness, and the associated map. -/
theorem main_theorem :
    (∀ n : ℕ, 1524 ≤ n → IsGreatest (pptNumbers n) 3) ∧
    (∀ i j, ∃ m : ℕ, R column_count i j = (m : ℂ)) ∧
    (∀ i j, ∃ q : ℚ, W column_count i j = (q : ℂ)) ∧
    (W column_count)ᵀ = W column_count ∧
    (R column_count).PosSemidef ∧ (gamma (R column_count)).PosSemidef ∧
    (R column_count).rank = 1603 ∧ (gamma (R column_count)).rank = 2286 ∧
    (W column_count * R column_count).trace = ↑((-21197/10000 : ℝ)) ∧
    (∀ x : System → ℂ, (rows x).rank ≤ 2 →
      energy x / (60000 * 10^4368) ≤ quad (W column_count) x) ∧
    rho column_count = ((R column_count).trace)⁻¹ • R column_count ∧
    (pptState (rho column_count) ∧ full (rho column_count)) ∧
    (∃ Φ : Channel (Fin 1524), choi Φ = W column_count ∧ positiveAt Φ 2 ∧ indecomposable Φ) := by sorry

/-- Lemma 1. Each cell realizes its plane and every overlap has a signed orientation. -/
theorem lemma_cells :
    (∀ c ∈ cells, ∀ u ∈ cell, (height (center c + u) : ℤ) = plane c (center c + u)) ∧
    (∀ c d u v, u ∈ cell → v ∈ cell → center c + u = center d + v → c ≠ d →
      signedContact c d u v ∨ signedContact d c v u) := by sorry

/-- Lemma 2. An exact nonzero row relation controls inner mass by active boundary mass. -/
theorem lemma_local (a : Row → ℂ) (u : Point → ℂ) (ha : a ≠ 0)
    (he : ∀ p ∈ triangles, relation a u p = 0) :
    94/100 * patchMass inner u ≤ patchMass (active a) u := by sorry

/-- Lemma 3. A normalized row with residual at most r incurs a bounded loss. -/
theorem lemma_repair (a : Row → ℂ) (u : Point → ℂ) (ha : unitRow a) (Y r : ℝ)
    (hu : √(patchMass cell u) ≤ Y) (he : ∀ p ∈ triangles, ‖relation a u p‖ ≤ r) :
    -200*Y*r-10000*r^2 ≤ patchMass (active a) u - 94/100 * patchMass inner u := by sorry

/-- Proposition 1. The global mass estimate for every matrix of rank at most two. -/
theorem proposition_sum (x : System → ℂ) (hr : (rows x).rank ≤ 2) :
    let y := coeff positions x
    let Y := size y
    let r := 2 * size (errorVec positions x) + 2 * eta * Y;
    -(127 * (200*Y*r + 10000*r^2)) ≤
      patchMass boundary (extend positions y) - 94/100 * patchMass interior (extend positions y) := by sorry

end Qutrit
