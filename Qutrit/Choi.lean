module
public import Qutrit.Factor

@[expose] public section
noncomputable section
namespace Qutrit
open Matrix Finset
open scoped ComplexOrder

abbrev Channel (P : Type) := Matrix Row Row ℂ →ₗ[ℂ] Matrix P P ℂ
variable {P : Type}

def amplify (Φ : Channel P) (d : ℕ) (A : Matrix (Fin d × Row) (Fin d × Row) ℂ) :
    Matrix (Fin d × P) (Fin d × P) ℂ :=
  of fun a b => Φ (of fun i j => A (a.1,i) (b.1,j)) a.2 b.2

def positiveAt (Φ : Channel P) (d : ℕ) : Prop :=
  ∀ A, A.PosSemidef → (amplify Φ d A).PosSemidef

def cpMap (Φ : Channel P) : Prop := ∀ d, positiveAt Φ d

def indecomposable (Φ : Channel P) : Prop :=
  ¬ ∃ Ψ Θ : Channel P, cpMap Ψ ∧ cpMap Θ ∧ ∀ A, Φ A = Ψ A + Θ Aᵀ

def unitEntry (i j : Row) : Matrix Row Row ℂ :=
  of fun k l => if i = k ∧ j = l then 1 else 0

def choi (Φ : Channel P) : Matrix (Coord P) (Coord P) ℂ :=
  of fun a b => Φ (unitEntry a.1 b.1) a.2 b.2

def blockMap (H : Matrix (Coord P) (Coord P) ℂ) : Channel P where
  toFun A := of fun p q => ∑ i, ∑ j, A i j * H (i,p) (j,q)
  map_add' A B := by ext; simp [add_mul,sum_add_distrib]
  map_smul' c A := by ext; simp [mul_assoc,Finset.mul_sum]

theorem choi_blocks (H : Matrix (Coord P) (Coord P) ℂ) : choi (blockMap H) = H := by
  ext ⟨i,p⟩ ⟨j,q⟩
  simp [choi,blockMap,unitEntry,ite_mul]
  rw [sum_eq_single i]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem choi_psd (Φ : Channel P) (h : cpMap Φ) : (choi Φ).PosSemidef := by
  let v := fun a : Row × Row => if a.1 = a.2 then (1:ℂ) else 0
  have he : choi Φ = amplify Φ 3 (vecMulVec v (star v)) := by
    ext ⟨i,p⟩ ⟨j,q⟩
    have e : unitEntry i j =
        of (fun k l => vecMulVec v (star v) (i,k) (j,l)) := by
      ext k l
      by_cases hk : i = k <;> by_cases hl : j = l <;> simp [unitEntry,v,hk,hl,vecMulVec_apply]
    simp only [choi,amplify,of_apply,e]
  rw [he]
  exact h 3 _ (posSemidef_vecMulVec_self_star v)

theorem indecomp_of_choi (H : Matrix (Coord P) (Coord P) ℂ)
    (h : ¬ ∃ A B, A.PosSemidef ∧ B.PosSemidef ∧ H = A + gamma B) :
    indecomposable (blockMap H) := by
  rintro ⟨Ψ,Θ,hΨ,hΘ,e⟩
  apply h
  refine ⟨choi Ψ,choi Θ,choi_psd _ hΨ,choi_psd _ hΘ,?_⟩
  have he : choi (blockMap H) = choi Ψ + gamma (choi Θ) := by
    ext ⟨i,p⟩ ⟨j,q⟩
    have et : (unitEntry i j)ᵀ = unitEntry j i := by ext; simp [unitEntry,and_comm]
    simp only [choi,gamma,of_apply,e,et,Matrix.add_apply]
  exact (choi_blocks H).symm.trans he

abbrev Two := Fin 2
def contracted (v : Two × Row → ℂ) (w : Two × P → ℂ) (a : Coord P) : ℂ :=
  ∑ k, star (v (k,a.1)) * w (k,a.2)

variable [Fintype P]

theorem contracted_rank (v : Two × Row → ℂ) (w : Two × P → ℂ) :
    (rows (contracted v w)).rank ≤ 2 := by
  let A : Matrix Row Two ℂ := of fun i k => star (v (k,i))
  let B : Matrix Two P ℂ := of fun k p => w (k,p)
  have e : rows (contracted v w) = A * B := rfl
  rw [e]
  exact (rank_mul_le_right A B).trans (by simpa [Two] using B.rank_le_card_height)

theorem amplification_identity (H : Matrix (Coord P) (Coord P) ℂ)
    (v : Two × Row → ℂ) (w : Two × P → ℂ) :
    star w ⬝ᵥ amplify (blockMap H) 2 (vecMulVec v (star v)) *ᵥ w =
    star (contracted v w) ⬝ᵥ H *ᵥ contracted v w := by
  let e : (Two × P × Two × P × Row × Row) ≃ (Row × P × Row × P × Two × Two) :=
    ⟨fun ⟨a,p,b,q,i,j⟩ => (i,p,j,q,b,a), fun ⟨i,p,j,q,b,a⟩ => (a,p,b,q,i,j),
      fun _ => rfl, fun _ => rfl⟩
  have he := Fintype.sum_equiv e
    (fun ⟨a,p,b,q,i,j⟩ => star (w (a,p)) * (v (a,i) * star (v (b,j)) * H (i,p) (j,q) * w (b,q)))
    (fun ⟨i,p,j,q,b,a⟩ => (star (w (a,p)) * v (a,i)) * (H (i,p) (j,q) * (star (v (b,j)) * w (b,q))))
    (by rintro ⟨a,p,b,q,i,j⟩; dsimp [e]; ring)
  simp only [Fintype.sum_prod_type] at he
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, amplify, blockMap,
    LinearMap.coe_mk, AddHom.coe_mk, of_apply, vecMulVec_apply, contracted,
    star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
  exact he

theorem blockMap_two (H : Matrix (Coord P) (Coord P) ℂ) (hh : H.IsHermitian)
    (hb : ∀ x, (rows x).rank ≤ 2 → 0 ≤ quad H x) :
    positiveAt (blockMap H) 2 := by
  have pure (v : Two × Row → ℂ) : (amplify (blockMap H) 2 (vecMulVec v (star v))).PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext ⟨a,p⟩ ⟨b,q⟩
      have hs (i j : Row) : star (H (j,q) (i,p)) = H (i,p) (j,q) :=
        congrArg (fun A => A (i,p) (j,q)) hh.eq
      simp only [conjTranspose_apply,amplify,blockMap,LinearMap.coe_mk,AddHom.coe_mk,
        of_apply,vecMulVec_apply,Pi.star_apply,star_sum,star_mul,star_star]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs]; ring
    intro w
    rw [amplification_identity]
    refine Complex.nonneg_iff.mpr ⟨hb _ (contracted_rank v w),?_⟩
    let z := contracted v w
    have e : star (star z ⬝ᵥ H *ᵥ z) = star z ⬝ᵥ H *ᵥ z := by
      conv_lhs => rw [star_dotProduct, star_star, star_mulVec, hh.eq, ← dotProduct_mulVec]
    have h := congrArg Complex.im e
    simp only [Complex.star_def,Complex.conj_im] at h
    change 0 = (star z ⬝ᵥ H *ᵥ z).im
    linarith
  intro A hA
  obtain ⟨V,rfl⟩ := factor_psd hA
  have e : amplify (blockMap H) 2 (V * Vᴴ) =
      ∑ t, amplify (blockMap H) 2 (vecMulVec (V.col t) (star (V.col t))) := by
    ext a b
    simp only [amplify,of_apply,Matrix.sum_apply,blockMap,LinearMap.coe_mk,AddHom.coe_mk,
      Matrix.mul_apply,conjTranspose_apply,vecMulVec_apply,Pi.star_apply,col,transpose_apply,sum_mul]
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
  rw [e]
  exact posSemidef_sum _ (fun t _ => pure (V.col t))

end Qutrit
