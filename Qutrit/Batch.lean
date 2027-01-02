module
public import Qutrit.Fast

@[expose] public section
noncomputable section
namespace Qutrit

/-- A pair represents the first natural number minus the second. -/
abbrev Pair := ℕ × ℕ
abbrev Array2 := ℕ → ℕ → Pair
def diffProd (a b c d : Pair) : Pair :=
  (a.1*b.1 + a.2*b.2 + c.1*d.2 + c.2*d.1,
   a.1*b.2 + a.2*b.1 + c.1*d.1 + c.2*d.2)
def stepPair (A : Array2) : Array2 := fun i j =>
  diffProd (A 0 0) (A (i+1) (j+1)) (A (i+1) 0) (A 0 (j+1))
def runs : ℕ → Array2 → Bool
  | 0, _ => true
  | n+1, A => Nat.blt (A 0 0).2 (A 0 0).1 && runs n (stepPair A)
def initial (x y : ℕ) : Array2 := fun k l =>
  let z := fastTable x y k l
  (z.toNat,(-z).toNat)
def checkRow : ℕ → ℕ → Bool
  | 0, j => runs 7 (initial 0 j)
  | i+1, j => runs 7 (initial (i+1) j) && checkRow i j

def matStep : List (List Pair) → List (List Pair)
  | (a00 :: r0) :: rest =>
    rest.map fun rowi =>
      match rowi with
      | ai0 :: ri => List.zipWith (fun a0j aij => diffProd a00 aij ai0 a0j) r0 ri
      | [] => []
  | _ => []

def matRuns : ℕ → List (List Pair) → Bool
  | 0, _ => true
  | n + 1, M =>
    match M with
    | (a00 :: _) :: _ => Nat.blt a00.2 a00.1 && matRuns n (matStep M)
    | _ => false

def tabRow {α : Type} (f : ℕ → α) : ℕ → ℕ → List α
  | 0, _ => []
  | k + 1, s => f s :: tabRow f k (s + 1)

def tabMat (A : Array2) (n : ℕ) : List (List Pair) :=
  tabRow (fun i => tabRow (A i) n 0) n 0

theorem tabRow_shift {α : Type} (f : ℕ → α) (k s : ℕ) :
    tabRow f k (s + 1) = tabRow (fun i => f (i + 1)) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    dsimp only [tabRow]
    exact congrArg (f (s + 1) :: ·) (ih (s + 1))

theorem tabRow_map {α β : Type} (g : α → β) (f : ℕ → α) (k s : ℕ) :
    (tabRow f k s).map g = tabRow (fun i => g (f i)) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    dsimp only [tabRow, List.map]
    exact congrArg (g (f s) :: ·) (ih (s + 1))

theorem tabRow_zipWith {α β γ : Type} (g : α → β → γ)
    (f₁ : ℕ → α) (f₂ : ℕ → β) (k s : ℕ) :
    List.zipWith g (tabRow f₁ k s) (tabRow f₂ k s) =
      tabRow (fun i => g (f₁ i) (f₂ i)) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    dsimp only [tabRow, List.zipWith]
    exact congrArg (g (f₁ s) (f₂ s) :: ·) (ih (s + 1))

theorem tabMat_step (A : Array2) (n : ℕ) :
    matStep (tabMat A (n + 1)) = tabMat (stepPair A) n := by
  unfold tabMat
  simp only [tabRow]
  rw [tabRow_shift (A 0) n 0, tabRow_shift (fun i => A i 0 :: tabRow (A i) n 1) n 0]
  dsimp only [matStep]
  rw [tabRow_map]
  congr 1
  funext i
  rw [tabRow_shift (A (i + 1)) n 0]
  dsimp only
  rw [tabRow_zipWith]
  rfl

theorem matRuns_tabMat (n : ℕ) (A : Array2) :
    matRuns n (tabMat A n) = runs n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    have hstep : matRuns (n + 1) (tabMat A (n + 1)) =
        (Nat.blt (A 0 0).2 (A 0 0).1 && matRuns n (matStep (tabMat A (n + 1)))) := rfl
    rw [runs, hstep, tabMat_step, ih]

def checkMatRow : ℕ → ℕ → Bool
  | 0, j => matRuns 7 (tabMat (initial 0 j) 7)
  | i + 1, j => matRuns 7 (tabMat (initial (i + 1) j) 7) && checkMatRow i j

theorem checkMatRow_eq (i j : ℕ) : checkMatRow i j = checkRow i j := by
  induction i with
  | zero => exact matRuns_tabMat 7 (initial 0 j)
  | succ i ih =>
    rw [checkMatRow, checkRow, ih, matRuns_tabMat 7 (initial (i + 1) j)]

end Qutrit
