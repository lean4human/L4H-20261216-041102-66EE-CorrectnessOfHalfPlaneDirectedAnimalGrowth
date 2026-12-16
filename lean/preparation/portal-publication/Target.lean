import Mathlib

def fourAnimal (S : Finset (ℕ × ℕ)) : Prop :=
  (0, 0) ∈ S ∧ ∀ p ∈ S, p = (0, 0) ∨
    ∃ q ∈ S, ∃ k : ℕ, k ≤ 3 ∧ p = (q.1 + k, q.2 + 1)

def leftHalf (p : ℕ × ℕ) : Prop := 2 * p.1 ≤ 3 * p.2

noncomputable def fourCount (side : (ℕ × ℕ) → Prop) (n : ℕ) : ℕ := by
  classical
  exact (((Finset.range (3 * n + 1) ×ˢ Finset.range (n + 1)).powerset).filter
    (fun S => S.card = n + 1 ∧ fourAnimal S ∧ ∀ p ∈ S, side p)).card

def unseenChildren (p : ℕ × ℕ) (seen : Finset (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range 4).map (fun k => (p.1 + k, p.2 + 1))).filter
    (fun q => decide (2 * q.1 ≤ 3 * q.2 ∧ q ∉ seen))

def scanFrontier (child : List (ℕ × ℕ) → Finset (ℕ × ℕ) → ℕ)
    (seen : Finset (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest =>
    let fresh := unseenChildren p seen
    child (fresh.reverse ++ rest) (seen ∪ fresh.toFinset) +
      scanFrontier child seen rest

def growthCount : ℕ → List (ℕ × ℕ) → Finset (ℕ × ℕ) → ℕ
  | 0, _, _ => 1
  | m + 1, pending, seen => scanFrontier (growthCount m) seen pending

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, growthCount (n + 1) [(0, 0)] {(0, 0)} = fourCount leftHalf n
