/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BeliefFunctions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Who took the silver spoons?

Only three people were in the house: the butler, the cook and the gardener. A detective knows
nothing else. Should the detective say that each of them did it with probability 1/3? That is also
what one would say if the thief had been drawn by lot. “I do not know” and “the chances are equal”
are different states of mind, but a probability does not show the difference.

Dempster and Shafer proposed to give each answer two numbers: how far the evidence supports it, and
how far the evidence leaves it open. This page follows the detective through two clues, a quarrel
between witnesses and an alibi.
-/

namespace BeliefFunctionsTest.Tour

open BeliefFunctions Finset

/-!
# A clue supports a set of suspects

A neighbour saw somebody in an apron leave the pantry. The butler and the cook wear aprons. The
detective trusts the neighbour with probability 4/5. With probability 1/5 the report is worth
nothing: then it could still be any of the three.

So 4/5 of the support goes to the set “butler or cook”, and 1/5 to the set of all three. Nothing
says how to divide the 4/5 between the butler and the cook, and it is left undivided. Such a
distribution of the support over sets is called a **mass function**: the masses are not
negative, they add up to 1, and the empty set gets nothing.
-/

/-- The suspects: 0 is the butler, 1 the cook and 2 the gardener. -/
abbrev Suspect := Fin 3

def neighbour (A : Finset Suspect) : ℚ :=
  if A = {0, 1} then 4 / 5 else if A = univ then 1 / 5 else 0

theorem isMass_neighbour : IsMass neighbour :=
  ⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel, by decide +kernel⟩

/-!
The **belief** in an answer, `bel`, is the mass of all sets that lie inside of it. This is the
support that implies the answer. The **plausibility**, `pl`, is the mass of all sets that meet it.
This is the support that does not exclude the answer.
-/

/-- Belief and plausibility of “butler or cook”, of “cook” and of “gardener”. -/
example : (bel neighbour {0, 1}, pl neighbour {0, 1}) = (4 / 5, 1) ∧
    (bel neighbour {1}, pl neighbour {1}) = (0, 1) ∧
    (bel neighbour {2}, pl neighbour {2}) = (0, 1 / 5) := by decide +kernel

/-!
The cook is not supported at all and fully plausible. The belief in “cook” and the belief in “not
the cook” do not add up to 1 here: they are 0 and 0. Belief adds up as a probability does only if
all the mass lies on single suspects (`bayesian_tfae`).

# Belief is the least probability

Suppose that a probability `p` gives every answer at least the belief that the evidence supports.
There are many such probabilities. One of them says that it was the butler for certain, another that
the butler and the cook have the chance 1/2 each. The set of all of them is called the **credal
set**. The smallest probability of an answer in this set is its belief, and the greatest is its
plausibility, on every finite set of possible answers.
-/

example {Ω : Type} [Fintype Ω] [DecidableEq Ω] {m : Finset Ω → ℚ} (hm : IsMass m)
    (A : Finset Ω) : IsLeast ((prob · A) '' credal m) (bel m A) ∧
      IsGreatest ((prob · A) '' credal m) (pl m A) :=
  ⟨isLeast_prob_credal hm A, isGreatest_prob_credal hm A⟩

/-!
Which functions are belief functions? One can say it without masses. For two answers the condition
is `Bel(A ∪ B) ≥ Bel(A) + Bel(B) - Bel(A ∩ B)`, where a probability has an equality. The same is
required for three and more answers, with the signs of inclusion and exclusion. Together with the
values 0 for the empty set and 1 for everything, and with the condition that no value is negative,
this is `IsBelief`. The masses can then be computed back from the beliefs, and there is only one
way to do it (`bel_injective`).
-/

example {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Finset Ω → ℚ} :
    IsBelief f ↔ ∃ m, IsMass m ∧ bel m = f := isBelief_iff

/-!
# Two clues together

Below the window is a print of a rubber boot. The cook and the gardener own such boots. The print is
smudged, and the detective trusts it with probability 3/5.

If the two clues have nothing to do with each other, their probabilities can be multiplied. With
4/5 · 3/5 = 12/25 both are right. Then only the cook is left, who wears an apron and owns boots.
-/

def print (A : Finset Suspect) : ℚ :=
  if A = {1, 2} then 3 / 5 else if A = univ then 2 / 5 else 0

/-!
![A square divided by the two clues; the largest part points to the cook](docs/clues.svg)

This is **Dempster’s rule**: intersect the sets and multiply the masses.
-/

/-- What the two clues say together. -/
def both : Finset Suspect → ℚ := combine neighbour print

example : both {1} = 12 / 25 ∧ both {0, 1} = 8 / 25 ∧ both {1, 2} = 3 / 25 ∧
    both univ = 2 / 25 := by decide +kernel

/-- Belief and plausibility of each suspect. -/
example : [0, 1, 2].map (fun s => (bel both {s}, pl both {s})) =
    [(0, 2 / 5), (12 / 25, 1), (0, 1 / 5)] := by decide +kernel

/-!
![Three bars: butler 0 to 2/5, cook 12/25 to 1, gardener 0 to 1/5](docs/intervals.svg)

Neither clue supports the cook alone. Both together do. The order in which the clues come in does
not matter, and neither does the way in which they are grouped.
-/

example {Ω : Type} [Fintype Ω] [DecidableEq Ω] {m₁ m₂ m₃ : Finset Ω → ℚ}
    (h₁ : IsMass m₁) (h₂ : IsMass m₂) (h₃ : IsMass m₃) :
    combine m₁ m₂ = combine m₂ m₁ ∧
      combine (combine m₁ m₂) m₃ = combine m₁ (combine m₂ m₃) :=
  ⟨combine_comm m₁ m₂, combine_assoc h₁ h₂ h₃⟩

/-!
The word “independent” carries the weight. If the detective hears the same neighbour twice and
combines the report with itself, the belief in “butler or cook” rises from 4/5 to 24/25, although
nothing new was learned. The rule cannot notice this mistake.
-/

example : bel (combine neighbour neighbour) {0, 1} = 24 / 25 := by decide +kernel

/-!
# When the witnesses quarrel

Clues can also exclude each other. The product of their masses then falls on the empty set. This
part is the **conflict**. Dempster’s rule drops it and scales the rest up, so that the sum is 1
again.

Zadeh gave an example against this. In our story, one witness gives the butler 0.99 and the cook
0.01. Another witness gives the gardener 0.99 and the cook 0.01. The only thing on which they agree
is that it was hardly the cook. Dempster’s rule makes it the cook, for certain.
-/

def first : Finset Suspect → ℚ := zadeh 0 1 (1 / 100)
def second : Finset Suspect → ℚ := zadeh 2 1 (1 / 100)

example : conflict first second = 9999 / 10000 ∧
    bel (combine first second) {1} = 1 := by decide +kernel

/-!
The conflict of 9999/10000 is a warning that is lost in the scaling. The result also hangs on a
detail: each witness excluded one suspect completely. Allow the first one to be mistaken with
probability 1/100, and the belief in the cook falls from 1 to about 2/100.
-/

/-- The first witness, with a mass of 1/100 for “I may be wrong about everything”. -/
def modest (A : Finset Suspect) : ℚ := 99 / 100 * first A + 1 / 100 * logical univ A

example : bel (combine modest second) {1} = 199 / 10099 := by decide +kernel

/-!
If the conflict is total, there is nothing to scale up, and the rule gives no mass function. For
mass functions this is the only case in which it fails (`isMass_combine_iff`).

# The cook has an alibi

Back to the apron and the boots. Now it turns out that the cook was in the village all day. The
detective learns for certain that it was the butler or the gardener. This is one more clue, with
all its mass on one set, and Dempster’s rule can be used for it as well. Every set loses the cook:

| before | mass | after |
| --- | --- | --- |
| cook | 12/25 | nobody: conflict |
| butler, cook | 8/25 | butler |
| cook, gardener | 3/25 | gardener |
| all three | 2/25 | butler, gardener |

The conflict of 12/25 is dropped, and the other masses are divided by 13/25.
-/

/-- `condition m E` is the mass function after one has learned `E`. -/
example : [0, 1, 2].map (fun s =>
      (bel (condition both {0, 2}) {s}, pl (condition both {0, 2}) {s})) =
    [(8 / 13, 10 / 13), (0, 0), (3 / 13, 5 / 13)] := by decide +kernel

/-!
For the plausibility this gives a formula that looks like the definition of conditional probability.
If all mass lies on single answers, it is that definition.
-/

example {Ω : Type} [Fintype Ω] [DecidableEq Ω] {m : Finset Ω → ℚ} (hm : IsMass m)
    (E A : Finset Ω) : pl (condition m E) A = pl m (A ∩ E) / pl m E :=
  pl_condition hm.sum_eq_one E A

example {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℚ} (hp : IsDistribution p)
    {E : Finset Ω} (hE : prob p E ≠ 0) (A : Finset Ω) :
    bel (condition (ofProb p) E) A = prob p (A ∩ E) / prob p E :=
  bel_condition_ofProb hp hE A

/-!
One might expect that the new belief is again the least probability, now over all members of the
credal set after each has been conditioned on `E`. That is false in general. Dempster’s rule keeps
only the members that gave `E` the greatest probability, and ignores the others
(`isLeast_condition`). For the butler this makes a difference. Some probabilities in the credal set
of `both` leave the butler no chance at all after the alibi, but the new belief is 8/13.
-/

/-- The cook did it with probability 4/5, and the gardener with 1/5. -/
def noButler : Suspect → ℚ := ![0, 4 / 5, 1 / 5]

example : noButler ∈ credal both ∧
    prob noButler ({0} ∩ {0, 2}) / prob noButler {0, 2} = 0 :=
  ⟨⟨⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel⟩, by decide +kernel⟩,
    by decide +kernel⟩

/-!
# Nested clues and degrees of surprise

If the sets that carry mass are nested, one inside the other, the clues never point in different
directions. Then the plausibility of “`A` or `B`” is the larger of the two plausibilities, and not
something like their sum. Such a function is called a **possibility measure**. The plausibility is
one if and only if the sets with mass are nested.
-/

example {Ω : Type} [Fintype Ω] [DecidableEq Ω] {m : Finset Ω → ℚ} (hm : IsMass m) :
    Consonant m ↔ IsPossibility (pl m) := consonant_iff_isPossibility hm

/-!
Spohn’s **ranking functions** use the numbers 0, 1, 2, … and `∞` instead. Each suspect gets a degree
of disbelief, and at least one gets 0. One *believes* what holds for all suspects of rank 0. Say the
butler has rank 0, the gardener 1 and the cook 3. Then the detective believes that it was the
butler. After learning that it was not the butler, the detective believes that it was the gardener.
-/

def ranks : Suspect → ℕ∞ := ![0, 3, 1]

example : Believes ranks {0} := believes_iff.mpr fun s hs => by
  fin_cases s <;> simp_all [ranks]

example : Believes (given ranks {1, 2}) {2} := by
  have h : rank ranks {1, 2} = 1 := by
    rw [Set.insert_eq, rank_union, rank_singleton, rank_singleton]; decide
  refine believes_given_iff.mpr fun s hs h' => ?_
  rw [h] at h'
  fin_cases s <;> simp_all [ranks]

/-!
On a finite set of answers the two pictures fit together. Turn the rank `n` into the possibility
`cⁿ` for a number `c` between 0 and 1. Then Dempster’s conditioning becomes the subtraction of ranks
(`pl_condition_eq_weight`, for an `E` whose rank is not infinite).
-/

end BeliefFunctionsTest.Tour
