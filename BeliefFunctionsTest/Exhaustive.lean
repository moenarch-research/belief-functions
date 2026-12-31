/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BeliefFunctions
import Mathlib.Data.Fin.VecNotation

/-! Exhaustive checks on small frames: for all set functions with few values, for all mass functions
with one or two focal sets, and for all pairs of such sets. -/

namespace BeliefFunctionsTest.Exhaustive

open BeliefFunctions Finset

/-- A set function on a frame with two points, given by its four values. -/
def onTwo (e a b u : Fin 4) (A : Finset (Fin 2)) : ℤ :=
  if A = ∅ then e.val else if A = {0} then a.val else if A = {1} then b.val else u.val

/-- On two points, a function with values in 0, …, 3 has nonnegative masses with nothing on the
empty set iff it is 0 on the empty set and superadditive. All 256 functions are checked. -/
example : ∀ e a b u : Fin 4,
    ((∀ A, 0 ≤ moebius (onTwo e a b u) A) ∧ moebius (onTwo e a b u) ∅ = 0) ↔
      e = 0 ∧ a.val + b.val ≤ u.val := by
  decide +kernel

/-- Möbius inversion in both directions, for all these functions. -/
example : ∀ e a b u : Fin 4, bel (moebius (onTwo e a b u)) = onTwo e a b u ∧
    moebius (bel (onTwo e a b u)) = onTwo e a b u := by decide +kernel

/-- The combination of two logical mass functions, for all pairs of sets of three points: the
certainty of the intersection, and the zero function if there is none. -/
example : ∀ A B : Finset (Fin 3), combine (logical A) (logical B) =
    if (A ∩ B).Nonempty then (logical (A ∩ B) : Finset (Fin 3) → ℚ) else 0 := by decide +kernel

/-- Belief, plausibility and commonality of the logical mass functions on three points. -/
example : ∀ A B : Finset (Fin 3),
    bel (logical A : Finset (Fin 3) → ℤ) B = (if A ⊆ B then 1 else 0) ∧
    pl (logical A : Finset (Fin 3) → ℤ) B = (if Disjoint A B then 0 else 1) ∧
    com (logical A : Finset (Fin 3) → ℤ) B = (if B ⊆ A then 1 else 0) := by decide +kernel

/-! ### Possibility and necessity -/

instance (P : Finset (Fin 2) → ℚ) : Decidable (IsPossibility P) :=
  decidable_of_iff (P ∅ = 0 ∧ P univ = 1 ∧ ∀ A B, P (A ∪ B) = max (P A) (P B))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.empty, h.univ, h.union⟩⟩

instance (N : Finset (Fin 2) → ℚ) : Decidable (IsNecessity N) :=
  decidable_of_iff (N ∅ = 0 ∧ N univ = 1 ∧ ∀ A B, N (A ∩ B) = min (N A) (N B))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.empty, h.univ, h.inter⟩⟩

/-- On two points the values on `∅` and on the frame are fixed, and of a point and its complement
one has to be fully possible, or one has to be not necessary at all. So the 256 functions with
values 0, 1/3, 2/3, 1 contain 7 possibility measures and 7 necessity measures. -/
example : ∀ e a b u : Fin 4,
    (IsPossibility (fun A => (onTwo e a b u A / 3 : ℚ)) ↔ e = 0 ∧ u = 3 ∧ (a = 3 ∨ b = 3)) ∧
    (IsNecessity (fun A => (onTwo e a b u A / 3 : ℚ)) ↔ e = 0 ∧ u = 3 ∧ (a = 0 ∨ b = 0)) := by
  decide +kernel

/-! ### Mass functions with two focal sets -/

/-- Half of the mass on `A` and half on `B`. -/
def halves (A B : Finset (Fin 3)) (C : Finset (Fin 3)) : ℚ := (logical A C + logical B C) / 2

/-- Belief takes the minimum on intersections iff plausibility takes the maximum on unions, and this
is the case iff one of the two focal sets contains the other. -/
example : ∀ A ∈ univ.erase ∅, ∀ B ∈ univ.erase ∅,
    (Consonant (halves A B) ↔ A ⊆ B ∨ B ⊆ A) ∧
    ((∀ C D, bel (halves A B) (C ∩ D) = min (bel (halves A B) C) (bel (halves A B) D)) ↔
      A ⊆ B ∨ B ⊆ A) ∧
    ((∀ C D, pl (halves A B) (C ∪ D) = max (pl (halves A B) C) (pl (halves A B) D)) ↔
      A ⊆ B ∨ B ⊆ A) := by
  unfold Consonant
  decide +kernel

/-- The six orders of the points. -/
def orders : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- The member of the set that comes first in the order. -/
def first (o : Fin 3 × Fin 3 × Fin 3) (B : Finset (Fin 3)) : Fin 3 :=
  if o.1 ∈ B then o.1 else if o.2.1 ∈ B then o.2.1 else o.2.2

/-- The probability of `C` if each focal set gives its mass to its first member. -/
def firstProb (o : Fin 3 × Fin 3 × Fin 3) (A B C : Finset (Fin 3)) : ℚ :=
  prob (allocate (dirac (first o)) (halves A B)) C

/-- **Belief and plausibility as envelopes.** The least of the six probabilities of `C` is the
belief in `C`, and the greatest one is the plausibility. The two focal sets can be exchanged, so `A`
is taken to be the one that is not larger. -/
example : ∀ A ∈ univ.erase ∅, ∀ B ∈ univ.erase ∅, #A ≤ #B → ∀ C,
    (∀ o ∈ orders, bel (halves A B) C ≤ firstProb o A B C ∧
      firstProb o A B C ≤ pl (halves A B) C) ∧
    (∃ o ∈ orders, firstProb o A B C = bel (halves A B) C) ∧
    ∃ o ∈ orders, firstProb o A B C = pl (halves A B) C := by
  decide +kernel

/-! ### Allocations -/

instance (g : Finset (Fin 2) → Fin 2 → ℚ) : Decidable (IsAllocation g) :=
  decidable_of_iff (∀ B, B.Nonempty → ((∀ ω, 0 ≤ g B ω) ∧ ∑ ω, g B ω = 1) ∧ ∀ ω ∉ B, g B ω = 0)
    ⟨fun h B hB => ⟨⟨(h B hB).1.1, (h B hB).1.2⟩, (h B hB).2⟩,
      fun h B hB => ⟨⟨(h B hB).1.nonneg, (h B hB).1.sum_eq_one⟩, (h B hB).2⟩⟩

/-- Of the 16 ways to assign a point to each set of two points, the ones that assign a member to
each nonempty set are allocations. -/
example : ∀ s : Finset (Fin 2) → Fin 2,
    IsAllocation (dirac s : _ → _ → ℚ) ↔ s {0} = 0 ∧ s {1} = 1 := by decide +kernel

/-! ### Ranking functions -/

/-- For a finite set of worlds the laws need to be checked only for finite sets. -/
theorem isRankingFunction_toFinset_iff (f : Finset (Fin 2) → ℕ∞) :
    IsRankingFunction (fun A : Set (Fin 2) => open Classical in f A.toFinset) ↔
      f univ = 0 ∧ f ∅ = ⊤ ∧ ∀ A B, f (A ∪ B) = min (f A) (f B) := by
  classical
  constructor
  · intro h
    refine ⟨by simpa using h.univ, by simpa using h.empty, fun A B => ?_⟩
    have := h.union A B
    simp only [Set.toFinset_union, toFinset_coe] at this
    convert this
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨by simpa using h₁, by simpa using h₂, fun A B => ?_⟩
    simp only [Set.toFinset_union]
    convert h₃ _ _

/-- The degrees of disbelief 0, 1, 2 and `∞`. -/
def degree : Fin 4 → ℕ∞ := ![0, 1, 2, ⊤]

/-- On two worlds the 256 functions with these values contain 7 ranking functions: the empty
proposition has rank `∞`, the certain one rank 0, and one of the two worlds has rank 0. -/
example (e a b u : Fin 4) :
    IsRankingFunction (fun A : Set (Fin 2) => open Classical in
      degree (if A.toFinset = ∅ then e else if A.toFinset = {0} then a else
        if A.toFinset = {1} then b else u)) ↔ e = 3 ∧ u = 0 ∧ (a = 0 ∨ b = 0) := by
  refine (isRankingFunction_toFinset_iff fun A =>
    degree (if A = ∅ then e else if A = {0} then a else if A = {1} then b else u)).trans ?_
  revert e a b u
  decide +kernel

end BeliefFunctionsTest.Exhaustive
