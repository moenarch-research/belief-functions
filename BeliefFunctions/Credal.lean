/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BeliefFunctions.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# The probabilities that agree with a belief function

`credal m` is the *credal set* of `m`: the probability distributions `p` with `bel m A ≤ p(A)` for
every proposition `A`. Then also `p(A) ≤ pl m A`.

One gets such a distribution by handing out the mass of each focal set to the members of that set.
The function `g` in `allocate g m` says how: `g B ω` is the share of `ω` in the mass of `B`.

* `allocate_mem_credal`: every allocation gives a member of the credal set.
* `isLeast_prob_credal`, `isGreatest_prob_credal`: for every `A` the belief in `A` is the least, and
  the plausibility the greatest, probability of `A` in the credal set. Both are attained. So a
  belief function is the lower envelope of its credal set. In particular the credal set is not
  empty (`credal_nonempty`).
* `pignistic m`: the *pignistic* distribution of Smets, which shares out each mass in equal parts.
  It lies between belief and plausibility (`bel_le_prob_pignistic`, `prob_pignistic_le_pl`).

The converse of the envelope theorem is false: the lower envelope of a set of distributions need
not be a belief function. There is an example in the tests.

## References

* A. P. Dempster, *Upper and lower probabilities induced by a multivalued mapping*, Annals of
  Mathematical Statistics 38 (1967)
* P. Smets and R. Kennes, *The transferable belief model*, Artificial Intelligence 66 (1994)
-/

@[expose] public section

namespace BeliefFunctions

open Finset

variable {Ω K : Type*} [Fintype Ω] [Field K]

/-- The credal set of `m`: the distributions that give every proposition at least the probability
`bel m A`. -/
def credal [LE K] (m : Finset Ω → K) : Set (Ω → K) :=
  {p | IsDistribution p ∧ ∀ A, bel m A ≤ prob p A}

/-- A rule that hands out the mass of each nonempty set to its members. -/
def IsAllocation [LE K] (g : Finset Ω → Ω → K) : Prop :=
  ∀ B, B.Nonempty → IsDistribution (g B) ∧ ∀ ω ∉ B, g B ω = 0

/-- The distribution that arises if the point `ω` gets the share `g B ω` of the mass of `B`. -/
def allocate (g : Finset Ω → Ω → K) (m : Finset Ω → K) (ω : Ω) : K := ∑ B, m B * g B ω

/-- The allocation that gives the whole mass of `B` to the point `s B`. -/
def dirac [DecidableEq Ω] (s : Finset Ω → Ω) (B : Finset Ω) (ω : Ω) : K := if ω = s B then 1 else 0

/-- The allocation in equal parts. -/
def equalShares [DecidableEq Ω] (B : Finset Ω) (ω : Ω) : K := if ω ∈ B then (#B : K)⁻¹ else 0

/-- The pignistic distribution (Smets): the mass of each set is shared equally among its
members. -/
def pignistic [DecidableEq Ω] (m : Finset Ω → K) : Ω → K := allocate equalShares m

/-- The probability of `A` after the masses are handed out: the mass of each set, times the share of
it that goes to `A`. -/
theorem prob_allocate (g : Finset Ω → Ω → K) (m : Finset Ω → K) (A : Finset Ω) :
    prob (allocate g m) A = ∑ B, m B * prob (g B) A := by
  simp only [prob, allocate, mul_sum]
  exact sum_comm

/-- The pignistic probability of a point: the sum of `m B / #B` over the sets that contain it. -/
theorem pignistic_apply [DecidableEq Ω] (m : Finset Ω → K) (ω : Ω) :
    pignistic m ω = ∑ B with ω ∈ B, m B / #B := by
  simp [pignistic, allocate, equalShares, sum_filter, div_eq_mul_inv]

variable [LinearOrder K] [IsStrictOrderedRing K] {m : Finset Ω → K}

/-- In terms of plausibility: the members of the credal set lie between belief and
plausibility. -/
theorem prob_le_pl [DecidableEq Ω] (hm : IsMass m) {p : Ω → K} (hp : p ∈ credal m)
    (A : Finset Ω) : prob p A ≤ pl m A := by
  have := hp.2 Aᶜ
  rw [hp.1.prob_compl] at this
  rw [hm.pl_eq]
  linarith

/-- Handing out the masses gives a member of the credal set. -/
theorem allocate_mem_credal (hm : IsMass m) {g : Finset Ω → Ω → K} (hg : IsAllocation g) :
    allocate g m ∈ credal m := by
  classical
  have hdist (B : Finset Ω) (hB : m B ≠ 0) := hg B (hm.nonempty_of_ne_zero hB)
  have hnn (B : Finset Ω) (A : Finset Ω) : 0 ≤ m B * prob (g B) A := by
    rcases eq_or_ne (m B) 0 with h | h
    · simp [h]
    · exact mul_nonneg (hm.nonneg B) (prob_nonneg (hdist B h).1.nonneg A)
  refine ⟨⟨fun ω => ?_, ?_⟩, fun A => ?_⟩
  · have := sum_nonneg fun B (_ : B ∈ univ) => hnn B {ω}
    rwa [← prob_allocate, prob_singleton] at this
  · change prob (allocate g m) univ = 1
    rw [prob_allocate, ← hm.sum_eq_one]
    refine sum_congr rfl fun B _ => ?_
    rcases eq_or_ne (m B) 0 with h | h
    · simp [h]
    · rw [(hdist B h).1.prob_univ, mul_one]
  · rw [prob_allocate, bel_eq_sum_ite]
    refine sum_le_sum fun B _ => ?_
    split_ifs with hBA
    · rcases eq_or_ne (m B) 0 with h | h
      · simp [h]
      · have : prob (g B) A = 1 := by
          rw [← (hdist B h).1.prob_univ, prob, prob]
          exact sum_subset (subset_univ A) fun ω _ hω => (hdist B h).2 ω fun h' => hω (hBA h')
        rw [this, mul_one]
    · exact hnn B A

section Dirac

variable [DecidableEq Ω]

/-- Giving each mass to one point is an allocation, if the point lies in the set. -/
theorem isAllocation_dirac {s : Finset Ω → Ω} (hs : ∀ B, B.Nonempty → s B ∈ B) :
    IsAllocation (dirac s : Finset Ω → Ω → K) := by
  refine fun B hB => ⟨⟨fun ω => ?_, ?_⟩, fun ω hω => ite_eq_right ?_⟩
  · simp only [Pi.zero_apply, dirac]
    split <;> simp
  · simp [dirac]
  · rintro rfl
    exact hω (hs B hB)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If each mass goes to one point, the probability of `A` is the mass that goes to points of
`A`. -/
theorem prob_allocate_dirac (s : Finset Ω → Ω) (m : Finset Ω → K) (A : Finset Ω) :
    prob (allocate (dirac s) m) A = ∑ B with s B ∈ A, m B := by
  rw [prob_allocate, sum_filter]
  exact sum_congr rfl fun B _ => by simp [prob, dirac]

/-- There is a member of the credal set that gives as much probability as possible to `F`, and,
subject to this, as much as possible to a larger set `E`. -/
theorem exists_mem_credal_prob_eq_pl (hm : IsMass m) {E F : Finset Ω} (hFE : F ⊆ E) :
    ∃ p ∈ credal m, prob p F = pl m F ∧ prob p E = pl m E := by
  obtain ⟨ω₀⟩ := hm.nonempty
  have hex (B : Finset Ω) : ∃ ω, (B.Nonempty → ω ∈ B) ∧
      ((B ∩ F).Nonempty → ω ∈ F) ∧ ((B ∩ E).Nonempty → ω ∈ E) := by
    by_cases hF : (B ∩ F).Nonempty
    · obtain ⟨ω, hω⟩ := hF
      obtain ⟨hB, hF⟩ := mem_inter.mp hω
      exact ⟨ω, fun _ => hB, fun _ => hF, fun _ => hFE hF⟩
    · by_cases hE : (B ∩ E).Nonempty
      · obtain ⟨ω, hω⟩ := hE
        obtain ⟨hB, hE⟩ := mem_inter.mp hω
        exact ⟨ω, fun _ => hB, fun h => absurd h hF, fun _ => hE⟩
      · by_cases hB : B.Nonempty
        · obtain ⟨ω, hω⟩ := hB
          exact ⟨ω, fun _ => hω, fun h => absurd h hF, fun h => absurd h hE⟩
        · exact ⟨ω₀, fun h => absurd h hB, fun h => absurd h hF, fun h => absurd h hE⟩
  choose s hsB hsF hsE using hex
  have key (A : Finset Ω) (hA : ∀ B : Finset Ω, (B ∩ A).Nonempty → s B ∈ A) :
      prob (allocate (dirac s) m) A = pl m A := by
    rw [prob_allocate_dirac, sum_filter, pl_eq_sum_ite]
    refine sum_congr rfl fun B _ => ?_
    rcases eq_or_ne (m B) 0 with h | h
    · simp [h]
    · refine ite_congr (propext ⟨fun h' => ?_, hA B⟩) (fun _ => rfl) fun _ => rfl
      exact ⟨s B, mem_inter.mpr ⟨hsB B (hm.nonempty_of_ne_zero h), h'⟩⟩
  exact ⟨_, allocate_mem_credal hm (isAllocation_dirac hsB), key F hsF, key E hsE⟩

/-- The plausibility of `A` is the greatest probability of `A` in the credal set. -/
theorem isGreatest_prob_credal (hm : IsMass m) (A : Finset Ω) :
    IsGreatest ((prob · A) '' credal m) (pl m A) := by
  constructor
  · obtain ⟨p, hp, hpA, -⟩ := exists_mem_credal_prob_eq_pl hm (Subset.refl A)
    exact ⟨p, hp, hpA⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact prob_le_pl hm hp A

/-- **Belief is a lower envelope**: the belief in `A` is the least probability of `A` in the
credal set. -/
theorem isLeast_prob_credal (hm : IsMass m) (A : Finset Ω) :
    IsLeast ((prob · A) '' credal m) (bel m A) := by
  constructor
  · obtain ⟨p, hp, hpA, -⟩ := exists_mem_credal_prob_eq_pl hm (Subset.refl Aᶜ)
    refine ⟨p, hp, ?_⟩
    rw [hp.1.prob_compl] at hpA
    rw [hm.bel_eq, ← hpA]
    exact (sub_sub_cancel _ _).symm
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.2 A

/-- The credal set of a mass function is not empty. -/
theorem credal_nonempty (hm : IsMass m) : (credal m).Nonempty :=
  (isLeast_prob_credal hm ∅).1.imp fun _ h => h.1

/-- One mass function gives at least as much belief to everything as another iff its credal set is
contained in that of the other. -/
theorem credal_subset_credal_iff {m' : Finset Ω → K} (hm : IsMass m) :
    credal m ⊆ credal m' ↔ ∀ A, bel m' A ≤ bel m A := by
  constructor
  · intro h A
    obtain ⟨p, hp, hpA⟩ := (isLeast_prob_credal hm A).1
    exact ((h hp).2 A).trans_eq hpA
  · exact fun h p hp => ⟨hp.1, fun A => (h A).trans (hp.2 A)⟩

/-- For a probability the credal set has one member. -/
theorem credal_ofProb {p : Ω → K} (hp : IsDistribution p) : credal (ofProb p) = {p} := by
  ext q
  refine ⟨fun hq => funext fun ω => ?_, ?_⟩
  · have h₁ := hq.2 {ω}
    have h₂ := prob_le_pl hp.isMass_ofProb hq {ω}
    rw [bel_ofProb, prob_singleton, prob_singleton] at h₁
    rw [pl_ofProb, prob_singleton, prob_singleton] at h₂
    exact le_antisymm h₂ h₁
  · rintro rfl
    exact ⟨hp, fun A => (bel_ofProb q A).le⟩

/-- Under the vacuous mass function every distribution is possible. -/
theorem credal_vacuous : credal (logical univ : Finset Ω → K) = {p | IsDistribution p} := by
  ext p
  refine ⟨fun h => h.1, fun h => ⟨h, fun A => ?_⟩⟩
  rw [bel_logical]
  split_ifs with hA
  · rw [univ_subset_iff.mp hA, IsDistribution.prob_univ h]
  · exact prob_nonneg h.nonneg A

/-! ### The pignistic distribution -/

/-- The equal division is an allocation. -/
theorem isAllocation_equalShares : IsAllocation (equalShares : Finset Ω → Ω → K) := by
  refine fun B hB => ⟨⟨fun ω => ?_, ?_⟩, fun ω hω => ite_eq_right hω⟩
  · simp only [Pi.zero_apply, equalShares]
    split
    · positivity
    · exact le_rfl
  · have : (#B : K) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
    simp [equalShares, sum_ite_mem, this]

/-- The pignistic distribution is a member of the credal set. -/
theorem pignistic_mem_credal (hm : IsMass m) : pignistic m ∈ credal m :=
  allocate_mem_credal hm isAllocation_equalShares

/-- The pignistic distribution is a probability distribution. -/
theorem isDistribution_pignistic (hm : IsMass m) : IsDistribution (pignistic m) :=
  (pignistic_mem_credal hm).1

/-- The pignistic probability is at least the degree of belief. -/
theorem bel_le_prob_pignistic (hm : IsMass m) (A : Finset Ω) : bel m A ≤ prob (pignistic m) A :=
  (pignistic_mem_credal hm).2 A

/-- The pignistic probability is at most the plausibility. -/
theorem prob_pignistic_le_pl (hm : IsMass m) (A : Finset Ω) : prob (pignistic m) A ≤ pl m A :=
  prob_le_pl hm (pignistic_mem_credal hm) A

/-- For a probability nothing changes. -/
theorem pignistic_ofProb {p : Ω → K} (hp : IsDistribution p) : pignistic (ofProb p) = p := by
  have := pignistic_mem_credal hp.isMass_ofProb
  rwa [credal_ofProb hp] at this

end Dirac

end BeliefFunctions
