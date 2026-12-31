# belief-functions

[![CI](https://github.com/moenarch-research/belief-functions/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/belief-functions/actions/workflows/ci.yml)

Dempster–Shafer belief functions, possibility measures and ranking functions, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/belief-functions/)** · [all definitions and theorems](https://moenarch-research.github.io/belief-functions/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`BeliefFunctions.Basic`](BeliefFunctions/Basic.lean) | mass functions on a finite frame; belief, plausibility and commonality; belief is additive iff all mass lies on singletons |
| [`BeliefFunctions.Moebius`](BeliefFunctions/Moebius.lean) | Möbius inversion with Mathlib’s incidence algebra; belief functions are the nonnegative, totally monotone functions with the values 0 on `∅` and 1 on the frame |
| [`BeliefFunctions.Combination`](BeliefFunctions/Combination.lean) | Dempster’s rule: commutative, associative, defined iff the conflict is not total; commonality functions multiply; Zadeh’s example |
| [`BeliefFunctions.Credal`](BeliefFunctions/Credal.lean) | the probabilities that dominate a belief function; belief and plausibility as least and greatest probability; the pignistic probability |
| [`BeliefFunctions.Conditioning`](BeliefFunctions/Conditioning.lean) | Dempster’s conditioning, with Bayes’ conditioning as the special case for probabilities; its description by the credal set |
| [`BeliefFunctions.Possibility`](BeliefFunctions/Possibility.lean) | possibility and necessity measures as the plausibility and belief functions of nested focal sets |
| [`BeliefFunctions.Ranking`](BeliefFunctions/Ranking.lean) | Spohn’s ranking functions: laws, belief, conditioning, and the translation of ranks into possibilities |

For example:

```lean
theorem isBelief_iff {f : Finset Ω → K} : IsBelief f ↔ ∃ m, IsMass m ∧ bel m = f

theorem combine_assoc (h₁ : IsMass m₁) (h₂ : IsMass m₂) (h₃ : IsMass m₃) :
    combine (combine m₁ m₂) m₃ = combine m₁ (combine m₂ m₃)

theorem isLeast_prob_credal (hm : IsMass m) (A : Finset Ω) :
    IsLeast ((prob · A) '' credal m) (bel m A)

theorem consonant_iff_isPossibility {m : Finset Ω → K} (hm : IsMass m) :
    Consonant m ↔ IsPossibility (pl m)
```

Masses can be rational numbers, so concrete cases can be computed. In Zadeh’s example two experts agree only on an answer to which both give the mass 1/100, and Dempster’s rule makes it certain:

```lean
example : combine (zadeh (0 : Fin 3) 1 (1 / 100 : ℚ)) (zadeh 2 1 (1 / 100)) {1} = 1 := by
  decide +kernel
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "BeliefFunctions"
git = "https://github.com/moenarch-research/belief-functions"
rev = "v0.1.0"
```

Then `import BeliefFunctions`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The frame of discernment is a finite type, and masses lie in any ordered field. Infinite frames are not covered. Only for ranking functions may the set of worlds be infinite. `isRankingFunction_iff`, which derives a ranking function from the laws for propositions, is for finite sets; `exists_isRankingFunction_ne_rank` is a counterexample for the natural numbers.

Mass functions give 0 to the empty set. If two mass functions are in total conflict, `combine` is the zero function, by Lean’s division by zero, and not a mass function (`isMass_combine_iff`). Associativity holds in that case too, as an equation between zero functions.

Dempster’s rule is meant for independent evidence. Independence is an assumption about the sources. It is not expressed in the library, so the theorems do not say when the rule should be used.

Every allocation of the masses gives a member of the credal set. The converse, that every member comes from an allocation, is not proved. The lower envelope of an arbitrary set of probabilities need not be a belief function; the tests have an example.

`isLeast_condition` describes Dempster’s conditioning by those members of the credal set that give the evidence its greatest probability, and assumes that its plausibility is not 0. This is the maximum likelihood rule of Gilboa and Schmeidler for the case of belief functions. Their general theorem is not covered, nor is the rule of Fagin and Halpern, which conditions all members of the credal set. The three prisoners in the tests show that the two rules differ.

Ranks are natural numbers or `∞`, not arbitrary ordinals as in Spohn’s paper of 1988. The connection with possibility uses a number `c` with `0 < c < 1` and turns the rank `n` into `cⁿ`.

Why degrees of belief should be additive, or need not be, is not discussed. Dutch books are treated in [decision-theory](https://github.com/moenarch-research/decision-theory), without a formal link to this library.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The numerical examples are proved with `decide +kernel`: Lean’s kernel computes the rational numbers.

## Related work

* [formal-papers](https://github.com/google-deepmind/formal-papers) has belief functions on Boolean algebras, with Möbius inversion and the equivalence with mass functions, in `PaperLib/MeasureTheory/Capacity`, capacities on finite sets with the probabilities that dominate them in `PaperLib/Probability/Decision/Capacity`, and possibility measures in `PaperLib/Probability/Possibility`.
* [formal-papers-2025](https://github.com/google-deepmind/formal-papers-2025) defines mass functions and Dempster’s rule for arXiv:2503.15544, and [formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023) defines lower and upper probabilities and rules for updating them, Dempster’s conditioning among them, for arXiv:2301.05655.
* [MeTTapedia](https://github.com/zariuq/MeTTapedia) has mass functions with belief, plausibility and Dempster’s rule (`lean/mettapedia/Mettapedia/ProbabilityTheory/BeliefFunctions`).
* [ZTL](https://github.com/inventor1975/ZTL) has belief and plausibility for lists of focal sets with natural numbers as masses (`lean/ZDempster.lean`).
* [gamen-lean](https://github.com/chapmanbe/gamen-lean) has executable definitions for ranking theory and plausibility (`Gamen/RankingTheory.lean`, `Gamen/Plausibility.lean`).
* [formal-epistemology](https://github.com/moenarch-research/formal-epistemology) treats belief as probability on finite spaces. The definitions of a distribution and of the probability of a proposition are the same here.

## Origin

Written for moenarch-research.

## References

* A. P. Dempster, *Upper and Lower Probabilities Induced by a Multivalued Mapping*, Annals of Mathematical Statistics 38 (1967)
* T. Denœux, [*Introduction to belief functions*](https://www.utc.fr/~tdenoeux/dokuwiki/_media/en/bfta2019_lecture1.pdf), lecture notes (2019)
* D. Dubois and H. Prade, *Possibility Theory* (1988)
* R. Fagin and J. Y. Halpern, [*A New Approach to Updating Beliefs*](https://arxiv.org/abs/1304.1119) (1990)
* I. Gilboa and D. Schmeidler, *Updating Ambiguous Beliefs*, Journal of Economic Theory 59 (1993)
* K. Genin and F. Huber, [*Formal Representations of Belief*](https://plato.stanford.edu/entries/formal-belief/), Stanford Encyclopedia of Philosophy
* G. Shafer, *A Mathematical Theory of Evidence* (1976)
* P. Smets and R. Kennes, *The Transferable Belief Model*, Artificial Intelligence 66 (1994)
* W. Spohn, *Ordinal Conditional Functions: A Dynamic Theory of Epistemic States* (1988)
* W. Spohn, *The Laws of Belief* (2012)
* L. A. Zadeh, *Fuzzy Sets as a Basis for a Theory of Possibility*, Fuzzy Sets and Systems 1 (1978)
* L. A. Zadeh, [*On the Validity of Dempster’s Rule of Combination of Evidence*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1979/ERL-m-79-24.pdf), memorandum UCB/ERL M79/24, Berkeley (1979)

## Licence

[Apache 2.0](LICENSE)
