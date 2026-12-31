/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BeliefFunctions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Worked examples from the literature, computed with rational numbers. -/

namespace BeliefFunctionsTest.Examples

open BeliefFunctions Finset

/-! ### A sensor that may be broken

Denœux's example. The answers are grass, road, tree, obstacle and sky, here 0 to 4. A sensor says
"tree or obstacle" and is broken with probability 0.1. -/

/-- The report of the first sensor. -/
def lidar (A : Finset (Fin 5)) : ℚ := if A = {2, 3} then 9 / 10 else if A = univ then 1 / 10 else 0

theorem isMass_lidar : IsMass lidar :=
  ⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The report is believed to the degree 0.9, and its negation not at all, but the negation is
still plausible to the degree 0.1. -/
example : bel lidar {2, 3} = 9 / 10 ∧ pl lidar {2, 3} = 1 ∧ bel lidar {2, 3}ᶜ = 0 ∧
    pl lidar {2, 3}ᶜ = 1 / 10 := by decide +kernel

/-- A second sensor says "grass or tree", and works with probability 0.8. -/
def camera (A : Finset (Fin 5)) : ℚ := if A = {0, 2} then 8 / 10 else if A = univ then 2 / 10 else 0

/-- Together the reports support "tree" to the degree 0.72. -/
example : conflict lidar camera = 0 ∧ combine lidar camera {2} = 72 / 100 ∧
    combine lidar camera {2, 3} = 18 / 100 ∧ combine lidar camera {0, 2} = 8 / 100 ∧
    combine lidar camera univ = 2 / 100 := by decide +kernel

/-- If the second sensor says "grass or road" instead, the reports conflict. -/
def camera' (A : Finset (Fin 5)) : ℚ :=
  if A = {0, 1} then 8 / 10 else if A = univ then 2 / 10 else 0

example : conflict lidar camera' = 72 / 100 ∧ combine lidar camera' {2, 3} = 9 / 14 ∧
    combine lidar camera' {0, 1} = 4 / 14 ∧ combine lidar camera' univ = 1 / 14 ∧
    combine lidar camera' ∅ = 0 := by decide +kernel

/-! ### Two witnesses

Shafer's example. Betty and Sally are reliable with probability 0.9 each. World 0: a limb fell on
the car. World 1: it did not. -/

/-- The testimony of a witness who says that the answer is in `A`. -/
def witness (A B : Finset (Fin 2)) : ℚ := if B = A then 9 / 10 else if B = univ then 1 / 10 else 0

/-- Two witnesses who agree support the claim to the degree 0.99. -/
example : bel (combine (witness {0}) (witness {0})) {0} = 99 / 100 := by decide +kernel

/-- Two witnesses who contradict each other support both claims to the degree 9/19. -/
example : bel (combine (witness {0}) (witness {1})) {0} = 9 / 19 ∧
    bel (combine (witness {0}) (witness {1})) {1} = 9 / 19 := by decide +kernel

/-- Counting the same witness twice makes a difference: Dempster's rule is not idempotent. This is
why it needs independent evidence. -/
example : combine (witness {0}) (witness {0}) ≠ witness {0} := by decide +kernel

/-! ### A coloured light

The example in the article on Dempster–Shafer theory in Wikipedia: red, yellow and green are 0, 1
and 2. -/

/-- The masses of the seven nonempty sets of colours. -/
def light (A : Finset (Fin 3)) : ℚ :=
  if A = {0} then 35 / 100 else if A = {1} then 25 / 100 else if A = {2} then 15 / 100 else
  if A = {0, 1} then 6 / 100 else if A = {0, 2} then 5 / 100 else if A = {1, 2} then 4 / 100 else
  if A = univ then 10 / 100 else 0

example : bel light {0, 1} = 66 / 100 ∧ pl light {0, 1} = 85 / 100 ∧ bel light {0, 2} = 55 / 100 ∧
    pl light {0, 2} = 75 / 100 ∧ bel light {1, 2} = 44 / 100 ∧ pl light {1, 2} = 65 / 100 ∧
    pl light {0} = 56 / 100 ∧ pl light {1} = 45 / 100 ∧ pl light {2} = 34 / 100 := by
  decide +kernel

/-- Möbius inversion gives back a mass from the degrees of belief. -/
example : moebius (bel light) {0, 1} = 6 / 100 ∧
    bel light {0, 1} - bel light {0} - bel light {1} = 6 / 100 := by decide +kernel

/-- The pignistic probability of red, between 0.35 and 0.56. -/
example : pignistic light 0 = 35 / 100 + 3 / 100 + 5 / 200 + 1 / 30 := by decide +kernel

/-! ### Zadeh's example

Zadeh's memorandum has two sources and the answers a, b, c. It is usually told of two doctors: one
gives meningitis (0) the probability 0.99, the other concussion (2), and both give a brain
tumour (1) the probability 0.01. -/

example : combine (zadeh (0 : Fin 3) 1 (1 / 100 : ℚ)) (zadeh 2 1 (1 / 100)) {1} = 1 ∧
    conflict (zadeh (0 : Fin 3) 1 (1 / 100 : ℚ)) (zadeh 2 1 (1 / 100)) = 9999 / 10000 := by
  decide +kernel

/-- If the first doctor allows for a mistake with probability 1/100, the result changes completely:
the tumour is then believed only to the degree 199/10099, which is about 2/100. -/
example : bel (combine (fun A => 99 / 100 * zadeh (0 : Fin 3) 1 (1 / 100 : ℚ) A +
    1 / 100 * logical univ A) (zadeh 2 1 (1 / 100))) {1} = 199 / 10099 := by decide +kernel

/-! ### The three prisoners

One of the prisoners `a`, `b`, `c` will be pardoned, each with probability 1/3. The guard names one
of `b`, `c` who will not be pardoned. The worlds are pairs of the pardoned prisoner and the
name: `(a, b)`, `(a, c)`, `(b, c)`, `(c, b)`. Nothing is known about how the guard chooses if `a` is
pardoned. -/

/-- The masses before the guard speaks. -/
def prisoners (A : Finset (Fin 4)) : ℚ :=
  if A = {0, 1} then 1 / 3 else if A = {2} then 1 / 3 else if A = {3} then 1 / 3 else 0

/-- Before the guard speaks, `a` has the chance 1/3. -/
example : bel prisoners {0, 1} = 1 / 3 ∧ pl prisoners {0, 1} = 1 / 3 := by decide +kernel

/-- The guard says `b`. By Dempster's conditioning, the chance of `a` is now exactly 1/2. -/
example : bel (condition prisoners {0, 3}) {0, 1} = 1 / 2 ∧
    pl (condition prisoners {0, 3}) {0, 1} = 1 / 2 := by decide +kernel

/-- A guard who names `b` with probability `t` if `a` is pardoned. -/
def guard (t : ℚ) : Fin 4 → ℚ := ![t / 3, (1 - t) / 3, 1 / 3, 1 / 3]

/-- All these guards agree with the masses. The usual solution has `t = 1/2` and the chance 1/3; the
extreme cases are 0 and 1/2. Dempster's conditioning keeps only the case `t = 1`, in which
the answer `b` is most probable. -/
theorem guard_mem_credal {t : ℚ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : guard t ∈ credal prisoners := by
  refine ⟨⟨fun ω => ?_, ?_⟩, fun A => ?_⟩
  · fin_cases ω <;> simp [guard] <;> linarith
  · simp [guard, Fin.sum_univ_succ]; ring
  · have key : ∀ A : Finset (Fin 4), bel prisoners A =
        (if 0 ∈ A ∧ 1 ∈ A then 1 / 3 else 0) + (if 2 ∈ A then 1 / 3 else 0) +
          (if 3 ∈ A then 1 / 3 else 0) := by decide +kernel
    have hp : prob (guard t) A = (if 0 ∈ A then t / 3 else 0) + (if 1 ∈ A then (1 - t) / 3 else 0) +
        (if 2 ∈ A then 1 / 3 else 0) + (if 3 ∈ A then 1 / 3 else 0) := by
      have : prob (guard t) A = ∑ ω, if ω ∈ A then guard t ω else 0 := by
        simp [prob, Finset.sum_ite_mem]
      rw [this, Fin.sum_univ_four]
      simp [guard]
    rw [key, hp]
    by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h1 : (1 : Fin 4) ∈ A <;> simp [h0, h1] <;> linarith

example : (fun t => prob (guard t) ({0, 1} ∩ {0, 3}) / prob (guard t) {0, 3}) 0 = 0 ∧
    (fun t => prob (guard t) ({0, 1} ∩ {0, 3}) / prob (guard t) {0, 3}) (1 / 2) = 1 / 3 ∧
    (fun t => prob (guard t) ({0, 1} ∩ {0, 3}) / prob (guard t) {0, 3}) 1 = 1 / 2 := by
  decide +kernel

/-- So Dempster's conditioning does not give the least conditional probability over all members of
the credal set. `isLeast_condition` is about those that make the answer `b` most probable. -/
example : ¬ IsLeast ((fun p => prob p ({0, 1} ∩ {0, 3}) / prob p {0, 3}) '' credal prisoners)
    (bel (condition prisoners {0, 3}) {0, 1}) := fun h => by
  have := h.2 ⟨guard 0, guard_mem_credal le_rfl zero_le_one, rfl⟩
  revert this
  decide +kernel

/-! ### Bayes' theorem as a special case

A fair die: given that the number is even, it is 6 with probability 1/3. -/

example : bel (condition (ofProb fun _ : Fin 6 => (1 / 6 : ℚ)) {1, 3, 5}) {5} = 1 / 3 := by
  rw [bel_condition_ofProb ⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel⟩
    (by decide +kernel)]
  decide +kernel

/-! ### Ellsberg's urn

One third of the balls are red (0), the others are black (1) or yellow (2) in unknown
proportion. -/

/-- What is known about the urn. -/
def urn (A : Finset (Fin 3)) : ℚ := if A = {0} then 1 / 3 else if A = {1, 2} then 2 / 3 else 0

/-- Red is a matter of chance, black is a matter of ignorance. The pignistic probabilities do not
show the difference. -/
example : bel urn {0} = 1 / 3 ∧ pl urn {0} = 1 / 3 ∧ bel urn {1} = 0 ∧ pl urn {1} = 2 / 3 ∧
    pignistic urn 0 = 1 / 3 ∧ pignistic urn 1 = 1 / 3 := by decide +kernel

/-! ### Possibility -/

/-- Nested focal sets: probably in `{0}`, certainly in `{0, 1, 2}`. -/
def nested (A : Finset (Fin 3)) : ℚ :=
  if A = {0} then 1 / 2 else if A = {0, 1} then 1 / 3 else if A = univ then 1 / 6 else 0

theorem isMass_nested : IsMass nested :=
  ⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel, by decide +kernel⟩

theorem consonant_nested : Consonant nested := by unfold Consonant; decide +kernel

example : IsPossibility (pl nested) :=
  (consonant_iff_isPossibility isMass_nested).mp consonant_nested

example : pl nested {1, 2} = 1 / 2 ∧ pl nested {1} = 1 / 2 ∧ pl nested {2} = 1 / 6 := by
  decide +kernel

/-- Dempster's rule leads out of the consonant mass functions. -/
example : ¬ Consonant (combine (witness {0}) (witness {1})) := by unfold Consonant; decide +kernel

/-! ### Ranks

The worlds: a sparrow that flies, one that does not, a penguin that does not fly, a penguin that
flies. Birds are by default sparrows, sparrows fly, penguins do not. -/

/-- The degrees of disbelief. -/
def birds : Fin 4 → ℕ∞ := ![0, 1, 1, 2]

example : IsRanking birds := ⟨0, rfl⟩

/-- One believes that the bird flies. -/
example : Believes birds {0, 3} := believes_iff.mpr fun w hw => by
  fin_cases w <;> simp_all [birds]

/-- On learning that it is a penguin one believes that it does not fly. -/
example : Believes (given birds {2, 3}) {1, 2} := by
  have hr : rank birds {2, 3} = 1 := by
    rw [Set.insert_eq, rank_union, rank_singleton, rank_singleton]
    decide
  refine believes_given_iff.mpr fun w hw h => ?_
  rw [hr] at h
  fin_cases w <;> simp_all [birds]

end BeliefFunctionsTest.Examples
