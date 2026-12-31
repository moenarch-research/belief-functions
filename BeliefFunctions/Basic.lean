/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Mass functions, belief and plausibility

The frame of discernment is a finite type `Ω`; its elements are the possible answers to one
question, and a proposition is a `Finset Ω`. Numbers come from an ordered field `K`. With `K = ℚ`
all quantities can be computed.

* `IsMass m`: `m : Finset Ω → K` is a mass function (a *basic probability assignment*). It is
  nonnegative, `m ∅ = 0`, and its values add up to 1. The number `m A` is the part of the evidence
  that says that the answer is in `A` and says no more than that. The sets with `m A ≠ 0` are the
  *focal sets*.
* `bel m A`: the degree of belief, the total mass of the subsets of `A`.
* `pl m A`: the plausibility, the total mass of the sets that meet `A`.
* `com m A`: the commonality, the total mass of the supersets of `A`.
* `logical A`: all mass on `A`. `logical univ` is the *vacuous* mass function, which stands for
  ignorance.
* `ofProb p`: the mass function of a probability distribution `p`, with all mass on singletons.
* `Bayesian m`: every focal set is a singleton. By `bayesian_tfae` this holds iff the belief
  function is additive, iff it agrees with the plausibility, iff it is a probability.

The definitions `IsDistribution` and `prob` are the same as those of the library
formal-epistemology.

## References

* G. Shafer, *A Mathematical Theory of Evidence* (1976)
* T. Denœux, *Introduction to belief functions*, lecture notes (2019)
-/

@[expose] public section

namespace BeliefFunctions

open Finset

variable {Ω K : Type*}

section Defs

variable [Fintype Ω]

/-- A mass function (basic probability assignment) on the subsets of a finite frame. -/
structure IsMass [Semiring K] [LE K] (m : Finset Ω → K) : Prop where
  /-- No mass is negative. -/
  nonneg : 0 ≤ m
  /-- The impossible proposition has no mass. -/
  empty : m ∅ = 0
  /-- The masses add up to 1. -/
  sum_eq_one : ∑ A, m A = 1

/-- The degree of belief in `A`: the total mass of the subsets of `A`. -/
def bel [AddCommMonoid K] (m : Finset Ω → K) (A : Finset Ω) : K := ∑ B ∈ A.powerset, m B

/-- The plausibility of `A`: the total mass of the sets that meet `A`. -/
def pl [AddCommMonoid K] [DecidableEq Ω] (m : Finset Ω → K) (A : Finset Ω) : K :=
  ∑ B with (B ∩ A).Nonempty, m B

/-- The commonality of `A`: the total mass of the supersets of `A`. -/
def com [AddCommMonoid K] [DecidableEq Ω] (m : Finset Ω → K) (A : Finset Ω) : K :=
  ∑ B with A ⊆ B, m B

/-- All mass on the one set `A`. This is a mass function if `A` is nonempty. -/
def logical [Zero K] [One K] [DecidableEq Ω] (A B : Finset Ω) : K := if B = A then 1 else 0

/-- A probability distribution on the frame. -/
structure IsDistribution [Semiring K] [LE K] (p : Ω → K) : Prop where
  /-- No probability is negative. -/
  nonneg : 0 ≤ p
  /-- The probabilities add up to 1. -/
  sum_eq_one : ∑ ω, p ω = 1

end Defs

/-- The probability of the event `A`. -/
def prob [AddCommMonoid K] (p : Ω → K) (A : Finset Ω) : K := ∑ ω ∈ A, p ω

/-- The mass function of a probability distribution: `p ω` on the singleton `{ω}`, and nothing on
the other sets. -/
def ofProb [AddCommMonoid K] [Fintype Ω] [DecidableEq Ω] (p : Ω → K) (B : Finset Ω) : K :=
  ∑ ω with {ω} = B, p ω

/-- A mass function is *Bayesian* if every focal set is a singleton. -/
def Bayesian [Zero K] (m : Finset Ω → K) : Prop := ∀ B, m B ≠ 0 → #B = 1

/-! ### Belief, plausibility and commonality -/

section Basic

variable [Fintype Ω] [DecidableEq Ω]

theorem bel_eq_sum_ite [AddCommMonoid K] (m : Finset Ω → K) (A : Finset Ω) :
    bel m A = ∑ B, if B ⊆ A then m B else 0 := by
  rw [bel, ← sum_filter]
  congr 1
  ext; simp

theorem pl_eq_sum_ite [AddCommMonoid K] (m : Finset Ω → K) (A : Finset Ω) :
    pl m A = ∑ B, if (B ∩ A).Nonempty then m B else 0 := sum_filter _ _

theorem com_eq_sum_ite [AddCommMonoid K] (m : Finset Ω → K) (A : Finset Ω) :
    com m A = ∑ B, if A ⊆ B then m B else 0 := sum_filter _ _

omit [Fintype Ω] [DecidableEq Ω] in
/-- The belief in the empty set is the mass of the empty set. -/
@[simp]
theorem bel_empty [AddCommMonoid K] (m : Finset Ω → K) : bel m ∅ = m ∅ := by simp [bel]

omit [DecidableEq Ω] in
/-- The belief in the whole frame is the sum of all masses. -/
theorem bel_univ [AddCommMonoid K] (m : Finset Ω → K) : bel m univ = ∑ A, m A := by simp [bel]

/-- The empty set has plausibility 0, whatever its mass. -/
@[simp]
theorem pl_empty [AddCommMonoid K] (m : Finset Ω → K) : pl m ∅ = 0 := by simp [pl]

/-- The commonality of the empty set is the sum of all masses. -/
theorem com_empty [AddCommMonoid K] (m : Finset Ω → K) : com m ∅ = ∑ A, m A := by simp [com]

/-- The commonality of the whole frame is its own mass. -/
@[simp]
theorem com_univ [AddCommMonoid K] (m : Finset Ω → K) : com m univ = m univ := by
  simp [com, univ_subset_iff, filter_eq']

/-- On singletons the commonality is the plausibility. -/
theorem com_singleton [AddCommMonoid K] (m : Finset Ω → K) (ω : Ω) : com m {ω} = pl m {ω} := by
  unfold com pl
  congr 1
  ext B
  simp [Finset.Nonempty]

/-- What does not support the complement of `A` is compatible with `A`. -/
theorem pl_add_bel_compl [AddCommMonoid K] (m : Finset Ω → K) (A : Finset Ω) :
    pl m A + bel m Aᶜ = ∑ B, m B := by
  rw [pl_eq_sum_ite, bel_eq_sum_ite, ← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  have h : B ⊆ Aᶜ ↔ ¬ (B ∩ A).Nonempty := by
    rw [subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty, not_nonempty_iff_eq_empty]
  by_cases hB : (B ∩ A).Nonempty <;> simp [h, hB]

end Basic

section Order

variable [Fintype Ω] [Field K] [LinearOrder K] {m : Finset Ω → K}

/-- The impossible proposition is believed to the degree 0. -/
theorem IsMass.bel_empty (hm : IsMass m) : bel m ∅ = 0 := by simp [hm.empty]

/-- The certain proposition is believed to the degree 1. -/
theorem IsMass.bel_univ (hm : IsMass m) : bel m univ = 1 := by
  rw [BeliefFunctions.bel_univ, hm.sum_eq_one]

/-- Focal sets, the sets with a mass other than 0, are not empty. -/
theorem IsMass.nonempty_of_ne_zero (hm : IsMass m) {B : Finset Ω} (h : m B ≠ 0) : B.Nonempty :=
  ne_empty_iff_nonempty.mp fun hB => h (hB ▸ hm.empty)

/-- There is a mass function on `Ω` only if `Ω` is nonempty. -/
theorem IsMass.nonempty (hm : IsMass m) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hm.sum_eq_one
  rw [univ_unique, sum_singleton, Subsingleton.elim default ∅, hm.empty] at this
  exact zero_ne_one this

section DecidableEq

variable [DecidableEq Ω]

/-- The plausibility of `A` is 1 minus the belief in its negation. -/
theorem IsMass.pl_eq (hm : IsMass m) (A : Finset Ω) : pl m A = 1 - bel m Aᶜ := by
  rw [eq_sub_iff_add_eq, pl_add_bel_compl, hm.sum_eq_one]

/-- Belief in terms of plausibility: `A` is believed as far as its negation is implausible. -/
theorem IsMass.bel_eq (hm : IsMass m) (A : Finset Ω) : bel m A = 1 - pl m Aᶜ := by
  rw [hm.pl_eq, compl_compl, sub_sub_cancel]

/-- The certain proposition has plausibility 1. -/
theorem IsMass.pl_univ (hm : IsMass m) : pl m univ = 1 := by
  rw [hm.pl_eq, compl_univ, hm.bel_empty, sub_zero]

/-- The empty set has commonality 1. -/
theorem IsMass.com_empty (hm : IsMass m) : com m ∅ = 1 := by
  rw [BeliefFunctions.com_empty, hm.sum_eq_one]

end DecidableEq

variable [IsStrictOrderedRing K]

/-- No degree of belief is negative. -/
theorem IsMass.bel_nonneg (hm : IsMass m) (A : Finset Ω) : 0 ≤ bel m A :=
  sum_nonneg fun B _ => hm.nonneg B

/-- A weaker proposition is believed at least as much. -/
theorem IsMass.bel_mono (hm : IsMass m) : Monotone (bel m) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h) fun B _ _ => hm.nonneg B

/-- No degree of belief is greater than 1. -/
theorem IsMass.bel_le_one (hm : IsMass m) (A : Finset Ω) : bel m A ≤ 1 :=
  (hm.bel_mono (subset_univ A)).trans_eq hm.bel_univ

/-- The belief in `A` is at least the mass of `A` itself. -/
theorem IsMass.le_bel (hm : IsMass m) (A : Finset Ω) : m A ≤ bel m A :=
  single_le_sum (fun B _ => hm.nonneg B) (mem_powerset_self A)

variable [DecidableEq Ω]

/-- Belief is at most plausibility. -/
theorem IsMass.bel_le_pl (hm : IsMass m) (A : Finset Ω) : bel m A ≤ pl m A := by
  rw [bel_eq_sum_ite, pl_eq_sum_ite]
  refine sum_le_sum fun B _ => ?_
  rcases eq_or_ne (m B) 0 with h | h
  · simp [h]
  · by_cases hB : B ⊆ A
    · rw [ite_eq_left hB, ite_eq_left]
      rw [inter_eq_left.mpr hB]
      exact hm.nonempty_of_ne_zero h
    · rw [ite_eq_right hB]
      split
      exacts [hm.nonneg B, le_rfl]

/-- No plausibility is negative. -/
theorem IsMass.pl_nonneg (hm : IsMass m) (A : Finset Ω) : 0 ≤ pl m A :=
  sum_nonneg fun B _ => hm.nonneg B

/-- No plausibility is greater than 1. -/
theorem IsMass.pl_le_one (hm : IsMass m) (A : Finset Ω) : pl m A ≤ 1 := by
  rw [hm.pl_eq]
  linarith [hm.bel_nonneg Aᶜ]

/-- A weaker proposition is at least as plausible. -/
theorem IsMass.pl_mono (hm : IsMass m) : Monotone (pl m) := fun A B h => by
  rw [hm.pl_eq, hm.pl_eq]
  linarith [hm.bel_mono (compl_subset_compl.mpr h)]

/-- The degrees of belief in a proposition and in its negation add up to at most 1. The rest is
the mass that decides neither. -/
theorem IsMass.bel_add_bel_compl_le (hm : IsMass m) (A : Finset Ω) :
    bel m A + bel m Aᶜ ≤ 1 := by
  have := hm.bel_le_pl A
  rw [hm.pl_eq] at this
  linarith

end Order

/-! ### Logical and Bayesian mass functions -/

section Examples

variable [Fintype Ω] [DecidableEq Ω] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- All mass on one nonempty set is a mass function. -/
theorem isMass_logical {A : Finset Ω} (hA : A.Nonempty) : IsMass (logical A : Finset Ω → K) where
  nonneg B := by unfold logical; split <;> simp
  empty := ite_eq_right hA.ne_empty.symm
  sum_eq_one := by simp [logical]

omit [Fintype Ω] [LinearOrder K] [IsStrictOrderedRing K] in
/-- With all mass on `A` one believes exactly what follows from `A`. -/
theorem bel_logical (A B : Finset Ω) :
    bel (logical A : Finset Ω → K) B = if A ⊆ B then 1 else 0 := by
  simp [bel, logical]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If one is certain of `A` and of nothing more, the sets that meet `A` are fully plausible, and
the others not at all. -/
theorem pl_logical (A B : Finset Ω) :
    pl (logical A : Finset Ω → K) B = if (A ∩ B).Nonempty then 1 else 0 := by
  simp [pl, logical]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If all mass is on `A`, the subsets of `A` have commonality 1, and the other sets 0. -/
theorem com_logical (A B : Finset Ω) :
    com (logical A : Finset Ω → K) B = if B ⊆ A then 1 else 0 := by
  simp [com, logical]

omit [DecidableEq Ω] [LinearOrder K] [IsStrictOrderedRing K] [Fintype Ω] in
/-- The probability of the event `{ω}` is the probability of `ω`. -/
theorem prob_singleton (p : Ω → K) (ω : Ω) : prob p {ω} = p ω := sum_singleton _ _

omit [IsStrictOrderedRing K] [DecidableEq Ω] in
/-- The whole frame has probability 1. -/
theorem IsDistribution.prob_univ {p : Ω → K} (hp : IsDistribution p) : prob p univ = 1 := hp.2

omit [Fintype Ω] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Probabilities of disjoint events add. -/
theorem prob_union_of_disjoint (p : Ω → K) {A B : Finset Ω} (h : Disjoint A B) :
    prob p (A ∪ B) = prob p A + prob p B := sum_union h

omit [Fintype Ω] [LinearOrder K] [IsStrictOrderedRing K] in
/-- The probability of `A`, split into the part in `B` and the part outside of `B`. -/
theorem prob_inter_add_sdiff (p : Ω → K) (A B : Finset Ω) :
    prob p (A ∩ B) + prob p (A \ B) = prob p A := sum_inter_add_sum_sdiff A B p

omit [IsStrictOrderedRing K] in
/-- The probability of the complement. -/
theorem IsDistribution.prob_compl {p : Ω → K} (hp : IsDistribution p) (A : Finset Ω) :
    prob p Aᶜ = 1 - prob p A := by
  rw [eq_sub_iff_add_eq', ← hp.prob_univ]
  exact sum_add_sum_compl A p

omit [Fintype Ω] [DecidableEq Ω] in
/-- No event has a negative probability. -/
theorem prob_nonneg {p : Ω → K} (hp : 0 ≤ p) (A : Finset Ω) : 0 ≤ prob p A :=
  sum_nonneg fun ω _ => hp ω

omit [Fintype Ω] [DecidableEq Ω] in
/-- A larger event has at least the same probability. -/
theorem prob_mono {p : Ω → K} (hp : 0 ≤ p) {A B : Finset Ω} (h : A ⊆ B) : prob p A ≤ prob p B :=
  sum_le_sum_of_subset_of_nonneg h fun ω _ _ => hp ω

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A sum over all sets, weighted by `ofProb p`, is a sum over the points. -/
theorem sum_ofProb_mul (p : Ω → K) (f : Finset Ω → K) :
    ∑ B, ofProb p B * f B = ∑ ω, p ω * f {ω} := by
  simp only [ofProb, sum_mul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  simp [ite_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The mass of `{ω}` is the probability of `ω`. -/
theorem ofProb_singleton (p : Ω → K) (ω : Ω) : ofProb p {ω} = p ω := by
  simp [ofProb, filter_eq']

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- For a probability distribution, belief is probability. -/
theorem bel_ofProb (p : Ω → K) (A : Finset Ω) : bel (ofProb p) A = prob p A := by
  have := sum_ofProb_mul p fun B => if B ⊆ A then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, singleton_subset_iff] at this
  rw [bel_eq_sum_ite, this, prob]
  simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- For a probability distribution, plausibility is probability. -/
theorem pl_ofProb (p : Ω → K) (A : Finset Ω) : pl (ofProb p) A = prob p A := by
  have := sum_ofProb_mul p fun B => if (B ∩ A).Nonempty then 1 else 0
  have h (ω : Ω) : (({ω} : Finset Ω) ∩ A).Nonempty ↔ ω ∈ A := by
    simp [Finset.Nonempty]
  simp only [mul_ite, mul_one, mul_zero, h] at this
  rw [pl_eq_sum_ite, this, prob]
  simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The mass function of a probability distribution is Bayesian. -/
theorem bayesian_ofProb (p : Ω → K) : Bayesian (ofProb p) := by
  intro B hB
  obtain ⟨ω, hω, -⟩ := exists_ne_zero_of_sum_ne_zero hB
  rw [← (mem_filter.mp hω).2, card_singleton]

/-- A probability distribution gives a mass function. -/
theorem IsDistribution.isMass_ofProb {p : Ω → K} (hp : IsDistribution p) : IsMass (ofProb p) where
  nonneg B := sum_nonneg fun ω _ => hp.nonneg ω
  empty := by simp [ofProb]
  sum_eq_one := by simpa [hp.sum_eq_one] using sum_ofProb_mul p fun _ => 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A Bayesian mass function is given by its values on the singletons. -/
theorem Bayesian.eq_ofProb {m : Finset Ω → K} (h : Bayesian m) :
    m = ofProb fun ω => m {ω} := by
  ext B
  by_cases hB : #B = 1
  · obtain ⟨ω, rfl⟩ := card_eq_one.mp hB
    rw [ofProb_singleton]
  · rw [not_not.mp (mt (h B) hB), not_not.mp (mt (bayesian_ofProb (fun ω => m {ω}) B) hB)]

/-- **When a belief function is a probability.** For a mass function `m` the following are
equivalent: all mass lies on singletons; belief is additive on disjoint propositions; the beliefs
in a proposition and its negation add up to 1; belief equals plausibility; belief is the
probability for some distribution. -/
theorem bayesian_tfae {m : Finset Ω → K} (hm : IsMass m) :
    List.TFAE [Bayesian m,
      ∀ A B, Disjoint A B → bel m (A ∪ B) = bel m A + bel m B,
      ∀ A, bel m A + bel m Aᶜ = 1,
      ∀ A, bel m A = pl m A,
      ∃ p, IsDistribution p ∧ ∀ A, bel m A = prob p A] := by
  tfae_have 1 → 5 := fun h => by
    refine ⟨fun ω => m {ω}, ⟨fun ω => hm.nonneg _, ?_⟩, fun A => ?_⟩
    · have := hm.sum_eq_one
      rw [h.eq_ofProb] at this
      simpa [this] using (sum_ofProb_mul (fun ω => m {ω}) fun _ => 1).symm
    · conv_lhs => rw [h.eq_ofProb]
      exact bel_ofProb _ A
  tfae_have 5 → 2 := by
    rintro ⟨p, -, hp⟩ A B hAB
    rw [hp, hp, hp, prob_union_of_disjoint p hAB]
  tfae_have 2 → 3 := fun h A => by
    rw [← h A Aᶜ disjoint_compl_right, union_compl, hm.bel_univ]
  tfae_have 3 → 4 := fun h A => by
    rw [hm.pl_eq, ← h A, add_sub_cancel_right]
  tfae_have 4 → 1 := fun h B hB => by
    obtain ⟨ω, hω⟩ := hm.nonempty_of_ne_zero hB
    by_contra hcard
    have hle : bel m {ω} + m B ≤ pl m {ω} := by
      have hB' : B ∉ ({ω} : Finset Ω).powerset := by
        intro hs
        rcases subset_singleton_iff.mp (mem_powerset.mp hs) with rfl | rfl
        · simp at hω
        · exact hcard (card_singleton ω)
      rw [bel, add_comm, ← sum_insert hB', pl, sum_filter]
      rw [← sum_filter]
      calc ∑ C ∈ insert B ({ω} : Finset Ω).powerset, m C
          = ∑ C ∈ (insert B ({ω} : Finset Ω).powerset).erase ∅, m C :=
            (sum_erase _ hm.empty).symm
        _ ≤ _ := by
            refine sum_le_sum_of_subset_of_nonneg (fun C hC => ?_) fun C _ _ => hm.nonneg C
            obtain ⟨hC₀, hC⟩ := mem_erase.mp hC
            rcases mem_insert.mp hC with rfl | hC
            · exact mem_filter.mpr ⟨mem_univ _, ω, by simpa using hω⟩
            · rcases subset_singleton_iff.mp (mem_powerset.mp hC) with rfl | rfl
              · exact absurd rfl hC₀
              · simp
    rw [← h] at hle
    exact hB (le_antisymm (by linarith) (hm.nonneg B))
  tfae_finish

/-- For a Bayesian mass function belief and plausibility agree. -/
theorem Bayesian.bel_eq_pl {m : Finset Ω → K} (h : Bayesian m) (hm : IsMass m) (A : Finset Ω) :
    bel m A = pl m A := by
  have := (bayesian_tfae hm).out 1 4
  exact this.mp h A

end Examples

end BeliefFunctions
