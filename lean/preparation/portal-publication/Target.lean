import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Set.Card

/- The Fishburn and classical containment predicates follow the TrureTuring
   FishburnDefs and NonnestingDefs modules (Apache-2.0), at
   83f09341cbb0bcc9a12ebf34cc5329ef751faf20. -/

/-- A Fishburn permutation has no adjacent ascent whose first entry has its
immediate predecessor in value at a later position. List indices start at zero. -/
def EggeFishburn3214123.isFishburn (p : List ℕ) : Prop :=
  ∀ i j, i + 1 < j → j < p.length →
    ¬ (p.getD i 0 = p.getD j 0 + 1 ∧ p.getD j 0 + 1 < p.getD (i + 1) 0)

/-- A classical permutation pattern occurs if replacing its ranks by strictly
increasing values produces a sublist of the permutation. -/
def EggeFishburn3214123.occurs (pattern p : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ value : ℕ → ℕ,
    (∀ r, 1 ≤ r → r < ranks → value r < value (r + 1)) ∧
    (∀ r, 1 ≤ r → r ≤ ranks → value r ∈ p) ∧
    (pattern.map value).Sublist p

/-- Fishburn permutations of the integers 1 through n avoiding every listed
classical pattern. -/
def EggeFishburn3214123.avoiders (n : ℕ) (patterns : List (List ℕ)) : Set (List ℕ) :=
  {p | p.Perm (List.range' 1 n) ∧ EggeFishburn3214123.isFishburn p ∧
    ∀ pattern ∈ patterns, ¬ EggeFishburn3214123.occurs pattern p}

/-- Egge, arXiv:2208.01484v1, Conjecture 10.17, equation (42).
Egge's Fibonacci number F_k is Nat.fib (k + 1), since F_0 = F_1 = 1. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (EggeFishburn3214123.avoiders n [[3, 2, 1], [1, 4, 2, 3], [4, 1, 2, 3]]).ncard =
      Nat.fib (n + 2) - 1 ∧
    (EggeFishburn3214123.avoiders n [[3, 2, 1], [3, 1, 2, 4], [4, 1, 2, 3]]).ncard =
      Nat.fib (n + 2) - 1
