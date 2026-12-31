/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BeliefFunctions.Combination
public import BeliefFunctions.Credal

/-!
# Dempster's conditioning and Bayes' conditioning

To learn that the answer is in `E` for certain is to receive the mass function `logical E`.
*Dempster's rule of conditioning* combines it with the old one: `condition m E`.

* `pl_condition`: `Pl(A | E) = Pl(A ∩ E) / Pl(E)`, which has the form of the usual definition of
  conditional probability, with plausibility for probability.
* `bel_condition`: `Bel(A | E) = (Bel(A ∪ Eᶜ) - Bel(Eᶜ)) / (1 - Bel(Eᶜ))`.
* `bel_condition_ofProb`: for a probability, Dempster's conditioning is Bayes' conditioning.
* `isLeast_condition`: in general, `Bel(A | E)` is the least conditional probability `p(A | E)` over
  those members `p` of the credal set that give `E` the greatest probability, `p(E) = Pl(E)`. The
  other members are ignored, although they agree with the old beliefs too. The tests contain the
  three prisoners, where Dempster's conditioning gives 1/2 and the conditional probabilities of all
  members run from 0 to 1/2.

Updating only the members that make the evidence most probable is the *maximum likelihood* rule of
Gilboa and Schmeidler, who relate it to Dempster's rule in a more general setting. Fagin and
Halpern condition all members instead, and get another belief function. That rule is not treated
here.

## References

* G. Shafer, *A Mathematical Theory of Evidence* (1976)
* I. Gilboa and D. Schmeidler, *Updating Ambiguous Beliefs*, Journal of Economic Theory 59 (1993)
* R. Fagin and J. Y. Halpern, *A New Approach to Updating Beliefs*, UAI 1990, arXiv:1304.1119
-/

@[expose] public section

namespace BeliefFunctions

open Finset

variable {Ω K : Type*} [Fintype Ω] [DecidableEq Ω] [Field K]

/-- Dempster's conditioning: combination with the certainty that `E` is the case. -/
def condition (m : Finset Ω → K) (E : Finset Ω) : Finset Ω → K := combine m (logical E)

/-- Combination with the certainty of `E` moves the mass of each set to its part in `E`. -/
theorem conj_logical_right (m : Finset Ω → K) (E A : Finset Ω) :
    conj m (logical E) A = ∑ B with B ∩ E = A, m B := by
  rw [conj, sum_filter, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_eq_single E]
  · simp [logical]
  · intro C _ hC
    simp [logical, hC]
  · simp

/-- What does not conflict with `E` is what makes `E` plausible. -/
theorem one_sub_conflict_logical {m : Finset Ω → K} (hm : ∑ A, m A = 1) (E : Finset Ω) :
    1 - conflict m (logical E) = pl m E := by
  rw [← conj_empty, conj_logical_right, sub_eq_iff_eq_add, ← hm, pl, ← sum_filter_add_sum_filter_not
    univ (fun B => (B ∩ E).Nonempty)]
  simp only [not_nonempty_iff_eq_empty]

/-- The masses after conditioning: each focal set is cut down to its part in `E`. -/
theorem condition_apply {m : Finset Ω → K} (hm : ∑ A, m A = 1) (E : Finset Ω) {A : Finset Ω}
    (hA : A.Nonempty) : condition m E A = (∑ B with B ∩ E = A, m B) / pl m E := by
  rw [condition, combine_of_nonempty _ _ hA, conj_logical_right, one_sub_conflict_logical hm]

/-- **Plausibility after conditioning**: `Pl(A | E) = Pl(A ∩ E) / Pl(E)`. If `Pl(E) = 0`, both sides
are 0 by division by zero. -/
theorem pl_condition {m : Finset Ω → K} (hm : ∑ A, m A = 1) (E A : Finset Ω) :
    pl (condition m E) A = pl m (A ∩ E) / pl m E := by
  have h₁ : pl (condition m E) A = (∑ B, conj m (logical E) B *
      if (B ∩ A).Nonempty then 1 else 0) / pl m E := by
    rw [pl_eq_sum_ite, sum_div]
    refine sum_congr rfl fun B _ => ?_
    split_ifs with h
    · rw [condition, combine_of_nonempty _ _ (h.mono inter_subset_left),
        one_sub_conflict_logical hm, mul_one]
    · simp
  rw [h₁, sum_conj_mul, pl_eq_sum_ite m (A ∩ E)]
  congr 1
  refine sum_congr rfl fun B _ => ?_
  rw [sum_eq_single E]
  · rw [inter_assoc, inter_comm E A]
    simp [logical]
  · intro C _ hC
    simp [logical, hC]
  · simp

variable [LinearOrder K] [IsStrictOrderedRing K] {m : Finset Ω → K} {E F : Finset Ω}

omit [IsStrictOrderedRing K] in
/-- A mass function is not in total conflict with the certainty of `E` iff `E` is not entirely
implausible. -/
theorem conflict_logical_ne_one_iff (hm : IsMass m) :
    conflict m (logical E) ≠ 1 ↔ pl m E ≠ 0 := by
  rw [← one_sub_conflict_logical hm.sum_eq_one, sub_ne_zero, ne_comm]

/-- One can condition on every proposition that is not entirely implausible. -/
theorem IsMass.condition (hm : IsMass m) (hE : pl m E ≠ 0) : IsMass (condition m E) := by
  have hne : E.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hE (h ▸ pl_empty m)
  exact hm.combine (isMass_logical hne) ((conflict_logical_ne_one_iff hm).mpr hE)

/-- After conditioning on `E` one is certain of `E`. -/
theorem bel_condition_self (hm : IsMass m) (hE : pl m E ≠ 0) : bel (condition m E) E = 1 := by
  rw [(hm.condition hE).bel_eq, pl_condition hm.sum_eq_one, inter_comm, inter_compl, pl_empty,
    zero_div, sub_zero]

/-- **Belief after conditioning**: `Bel(A | E) = (Bel(A ∪ Eᶜ) - Bel(Eᶜ)) / (1 - Bel(Eᶜ))`. -/
theorem bel_condition (hm : IsMass m) (hE : pl m E ≠ 0) (A : Finset Ω) :
    bel (condition m E) A = (bel m (A ∪ Eᶜ) - bel m Eᶜ) / (1 - bel m Eᶜ) := by
  rw [(hm.condition hE).bel_eq, pl_condition hm.sum_eq_one, ← hm.pl_eq, hm.pl_eq (Aᶜ ∩ E),
    compl_inter, compl_compl, eq_div_iff hE, sub_mul, div_mul_cancel₀ _ hE, hm.pl_eq E]
  ring

/-- Conditioning twice is conditioning on both. -/
theorem condition_condition (hm : IsMass m) (h : (E ∩ F).Nonempty) :
    condition (condition m E) F = condition m (E ∩ F) := by
  rw [condition, condition, combine_assoc hm (isMass_logical (h.mono inter_subset_left))
    (isMass_logical (h.mono inter_subset_right)), combine_logical h, condition]

/-- **Bayes' conditioning is a special case**: for the mass function of a probability, belief after
Dempster's conditioning is the conditional probability. -/
theorem bel_condition_ofProb {p : Ω → K} (hp : IsDistribution p) (hE : prob p E ≠ 0)
    (A : Finset Ω) : bel (condition (ofProb p) E) A = prob p (A ∩ E) / prob p E := by
  have hm := hp.isMass_ofProb
  have hE' : pl (ofProb p) E ≠ 0 := by rwa [pl_ofProb]
  have hb : Bayesian (condition (ofProb p) E) := (bayesian_ofProb p).combine _
  rw [hb.bel_eq_pl (hm.condition hE') A, pl_condition hm.sum_eq_one, pl_ofProb,
    pl_ofProb]

/-- **Dempster's conditioning as an envelope.** The belief in `A` after conditioning on `E` is the
least conditional probability `p(A | E)` over the members `p` of the credal set for which `p(E)` is
as large as possible, namely `Pl(E)`. -/
theorem isLeast_condition (hm : IsMass m) (hE : pl m E ≠ 0) (A : Finset Ω) :
    IsLeast ((fun p => prob p (A ∩ E) / prob p E) '' {p ∈ credal m | prob p E = pl m E})
      (bel (condition m E) A) := by
  have hpos : 0 < pl m E := lt_of_le_of_ne (hm.pl_nonneg E) hE.symm
  have hb : bel (condition m E) A = (pl m E - pl m (E \ A)) / pl m E := by
    rw [(hm.condition hE).bel_eq, pl_condition hm.sum_eq_one, sub_div, div_self hE,
      sdiff_eq_inter_compl, inter_comm]
  have hp (p : Ω → K) : prob p (A ∩ E) = prob p E - prob p (E \ A) := by
    rw [eq_sub_iff_add_eq, inter_comm, prob_inter_add_sdiff]
  constructor
  · obtain ⟨p, hmem, h₁, h₂⟩ := exists_mem_credal_prob_eq_pl hm (sdiff_subset (s := E) (t := A))
    refine ⟨p, ⟨hmem, h₂⟩, ?_⟩
    simp only [hp, h₁, h₂, hb]
  · rintro _ ⟨p, ⟨hmem, h₂⟩, rfl⟩
    simp only [hp, h₂, hb]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (prob_le_pl hm hmem _) _) hpos.le

end BeliefFunctions
