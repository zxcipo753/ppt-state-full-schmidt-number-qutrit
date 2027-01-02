module

public import Qutrit.Schmidt

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q] (e : P ↪ Q)

def inc (i : Coord P) : Coord Q := (i.1, e i.2)

def insertion : Matrix (Coord Q) (Coord P) ℂ := of fun i j => if inc e j = i then 1 else 0

omit [Fintype P] [Fintype Q] [DecidableEq Q] in
theorem inc_injective : Function.Injective (inc e) := by
  intro i j h
  exact Prod.ext (congrArg (fun z : Coord Q => z.1) h) (e.injective (congrArg (fun z : Coord Q => z.2) h))

omit [Fintype P] in
theorem isometry [DecidableEq P] : (insertion e)ᴴ * insertion e = 1 := by
  ext i j
  simp [mul_apply, insertion, apply_ite, one_apply, (inc_injective e).eq_iff, eq_comm]

def embed (A : Matrix (Coord P) (Coord P) ℂ) :=
  insertion e * A * (insertion e)ᴴ

omit [Fintype Q] in
theorem embed_entry (A : Matrix (Coord P) (Coord P) ℂ) (i j : Coord Q) :
    embed e A i j = ∑ b : P, ∑ a : P,
      if e a = i.2 ∧ e b = j.2 then A (i.1,a) (j.1,b) else 0 := by
  simp only [embed, mul_apply, insertion, of_apply, inc, Prod.ext_iff, conjTranspose_apply,
    Fintype.sum_prod_type_right]
  simp [ite_and, ite_mul, apply_ite, Finset.sum_ite_irrel, and_comm]
  
omit [Fintype Q] in
theorem gamma_embed (A : Matrix (Coord P) (Coord P) ℂ) :
    gamma (embed e A) = embed e (gamma A) := by
  ext i j
  rw [gamma, of_apply, embed_entry, embed_entry]
  rfl

omit [Fintype Q] in
theorem compress_embed (A : Matrix (Coord P) (Coord P) ℂ) :
    (embed e A).submatrix (inc e) (inc e) = A := by
  ext i j
  rw [submatrix_apply, embed_entry]
  classical
  simp [inc, e.injective.eq_iff, ite_and]

theorem embed_ppt [DecidableEq P] {A : Matrix (Coord P) (Coord P) ℂ} (h : pptState A) :
    pptState (embed e A) := by
  refine ⟨h.1.mul_mul_conjTranspose_same _, ?_, ?_⟩
  · rw [gamma_embed]
    exact h.2.1.mul_mul_conjTranspose_same _
  · rw [embed, trace_mul_cycle, isometry, Matrix.one_mul, h.2.2]

theorem embed_full {A : Matrix (Coord P) (Coord P) ℂ} (h : full A) : full (embed e A) := by
  obtain ⟨⟨n,B,rfl,_⟩,hn⟩ := h
  constructor
  · have hg := ensemble_gram (insertion e * B)
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (insertion e) B] at hg
    exact hg
  · rintro ⟨m,C,hc,hr⟩
    apply hn
    refine ⟨m,C.submatrix (inc e) id, ?_, fun l => ?_⟩
    · rw [← compress_embed e (B * Bᴴ), ← hc, submatrix_mul _ _ _ id _ Function.bijective_id]
      rfl
    · exact ((rows (C.col l)).rank_submatrix_le id e).trans (hr l)

end Qutrit
