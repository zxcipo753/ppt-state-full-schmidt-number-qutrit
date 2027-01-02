module

public import Qutrit.Owners

@[expose] public section
noncomputable section
namespace Qutrit

open Matrix Finset
open scoped ComplexOrder

def localBases : Finset Point := triangles.biUnion fun t => univ.image fun i => t - step i

set_option maxRecDepth 200000 in
theorem base_count : #localBases = 18 := by decide

theorem base_bounds {t : Point} (ht : t ∈ localBases) :
    -3 ≤ t.1 ∧ t.1 ≤ 1 ∧ -3 ≤ t.2 ∧ t.2 ≤ 1 ∧ -3 ≤ t.1+t.2 ∧ t.1+t.2 ≤ 1 := by
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have h := triangle_bounds hu
  fin_cases i <;> simp [step] <;> omega

def code (c z : Point) : Point × Bool :=
  (center c + z, decide (plane c (center c + z) % 2 = 1))

theorem code_injective (c : Point) : Function.Injective (code c) := by
  intro x y h
  exact add_left_cancel (show center c + x = center c + y from
    congrArg (fun w : Point × Bool => w.1) h)

theorem displacement_odd (c d u v : Point) (hu : u ∈ localBases) (hv : v ∈ localBases)
    (ne : c ≠ d) (he : center d + v = center c + u) :
    plane (d-c) u = 1 ∨ plane (d-c) u = -1 := by
  have ha := base_bounds hu
  have hb := base_bounds hv
  have hn : d - c = (-1,0) ∨ d - c = (0,1) ∨ d - c = (1,-1) ∨
      d - c = (1,0) ∨ d - c = (0,-1) ∨ d - c = (-1,1) := by
    simp only [ne_eq,Prod.ext_iff,center,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
      at he ne ⊢
    omega
  simp only [center, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at he
  rcases hn with h|h|h|h|h|h <;> rw [h] <;>
    simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at h <;> norm_num [plane] <;> omega

theorem parity_contradiction {x y z : ℤ} (e : x-y = z) (hz : z = 1 ∨ z = -1)
    (h : x % 2 = 1 ↔ y % 2 = 1) : False := by omega

theorem image_separation (C A : Finset Point) (f : Point → Point → Point × Bool)
    (h : ∀ c d u v, c ≠ d → u ∈ A → v ∈ A → f d v = f c u → False) :
    (C : Set Point).PairwiseDisjoint fun c => A.image (f c) := by
  intro c _ d _ ne
  apply disjoint_left.mpr
  intro s hx hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,e⟩ := mem_image.mp hy
  exact h c d u v ne hu hv e

theorem code_disjoint (C : Finset Point) :
    (C : Set Point).PairwiseDisjoint fun c => localBases.image (code c) := by
  apply image_separation
  intro c d u v ne hu hv e
  simp only [code,Prod.mk.injEq,decide_eq_decide] at e
  obtain ⟨he,hp⟩ := e
  rw [he] at hp
  have hn := displacement_odd c d u v hu hv ne he
  exact parity_contradiction (plane_change c d u) hn hp

def globalCodes := cells.biUnion fun c => localBases.image (code c)

theorem codes_count : #globalCodes = 2286 := by
  rw [globalCodes, card_biUnion (code_disjoint cells)]
  have he (c) : #(localBases.image (code c)) = 18 :=
    (card_image_of_injective _ (code_injective c)).trans base_count
  simp only [he, sum_const, smul_eq_mul, center_count]

variable {P : Type} (p : P → Point)

theorem label_eq (c t : Point) (hc : c ∈ cells) (ht : t ∈ triangles)
    (i : Coord P) (he : center c + t = p i.2) :
    label p (parity p) i = code c (t - step i.1) := by
  have hh := triangle_height c t hc ht i.1
  have hu := plane_step c (center c + t - step i.1) i.1
  rw [sub_add_cancel] at hu
  simp only [label, parity, base, code, site, ← he, ← add_sub_assoc, Prod.mk.injEq,
    decide_eq_decide]
  exact ⟨trivial, by omega⟩

theorem range_labels (hp : covers p) (hg : withinGrid p) :
    Set.range (label p (parity p)) = (globalCodes : Set (Point × Bool)) := by
  ext a
  change (∃ i, label p (parity p) i = a) ↔ a ∈ globalCodes
  rw [globalCodes, mem_biUnion]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨c,hc,t,ht,he⟩ := hg i.2
    refine ⟨c,hc,mem_image.mpr ⟨t - step i.1, ?_, (label_eq p c t hc ht i he).symm⟩⟩
    exact mem_biUnion.mpr ⟨t,ht,mem_image.mpr ⟨i.1,mem_univ _,rfl⟩⟩
  · rintro ⟨c,hc,hs⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    obtain ⟨t,ht,he⟩ := mem_biUnion.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    obtain ⟨q,hq⟩ := triangle_column p hp hc ht
    exact ⟨(j,q),label_eq p c t hc ht (j,q) hq.symm⟩

end Qutrit
