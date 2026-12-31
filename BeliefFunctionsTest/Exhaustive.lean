/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BeliefFunctions

/-! Exhaustive checks on small frames. The numbers are whole thirds or halves, multiplied out, so
that everything can be computed with integers. -/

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

end BeliefFunctionsTest.Exhaustive
