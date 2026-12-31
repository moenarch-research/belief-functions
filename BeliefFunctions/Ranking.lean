/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BeliefFunctions.Conditioning
public import BeliefFunctions.Possibility
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Finite.Basic

/-!
# Spohn's ranking functions

A *ranking function* gives each world a degree of disbelief, a natural number or `∞`; at least one
world has rank 0. The rank of a proposition is the least rank of its worlds, and the rank of the
empty proposition is `∞`. A proposition is *believed* if its negation has positive rank. The set of
worlds may be infinite, except where a theorem says otherwise. Spohn's paper of 1988 allows all
ordinals as ranks and gives the empty proposition none.

* `IsRankingFunction`: the laws for the ranks of propositions. On a finite set they characterise the
  functions `rank κ` (`isRankingFunction_iff`); on an infinite set they do not
  (`exists_isRankingFunction_ne_rank`).
* `believes_iff`, `believes_sInter`: what is believed is what holds in all worlds of rank 0. So
  belief is consistent and closed under consequences and arbitrary conjunctions.
* `given κ B`: conditioning on `B`. `rank_inter`, `rank_eq_min`, `condRank_add_comm` are the
  counterparts of the product rule, of total probability and of Bayes' theorem.
* `shift κ A n`: Spohn's `A → n` conditioning, after which `A` is believed with the degree `n`. It
  can be undone (`shift_shift`).
* `weight c n = cⁿ` for `0 < c < 1` turns ranks into degrees of possibility
  (`isPossibility_weight_rank`), and `pl_condition_eq_weight` says that then Dempster's
  conditioning becomes conditioning of ranks.

## References

* W. Spohn, *Ordinal conditional functions: a dynamic theory of epistemic states* (1988)
* W. Spohn, *The Laws of Belief* (2012)
* K. Genin and F. Huber, *Formal Representations of Belief*, Stanford Encyclopedia of
  Philosophy, § 3.5
-/

@[expose] public section

namespace BeliefFunctions

variable {W : Type*}

/-- A pointwise ranking function: some world is not disbelieved at all. -/
def IsRanking (κ : W → ℕ∞) : Prop := ∃ w, κ w = 0

/-- The rank of a proposition: the least rank of its worlds, and `∞` for the empty set. -/
noncomputable def rank (κ : W → ℕ∞) (A : Set W) : ℕ∞ := ⨅ w ∈ A, κ w

/-- The laws of ranks for propositions. -/
structure IsRankingFunction (ϱ : Set W → ℕ∞) : Prop where
  /-- The certain proposition is not disbelieved. -/
  univ : ϱ Set.univ = 0
  /-- The impossible proposition is disbelieved without limit. -/
  empty : ϱ ∅ = ⊤
  /-- A disjunction is disbelieved as much as the less disbelieved of its parts. -/
  union : ∀ A B, ϱ (A ∪ B) = min (ϱ A) (ϱ B)

variable {κ : W → ℕ∞} {A B : Set W}

/-- The rank of `A` is at least `n` iff all worlds of `A` have at least the rank `n`. -/
theorem le_rank {n : ℕ∞} : n ≤ rank κ A ↔ ∀ w ∈ A, n ≤ κ w := le_iInf₂_iff

/-- The rank of a proposition is at most the rank of each of its worlds. -/
theorem rank_le {w : W} (h : w ∈ A) : rank κ A ≤ κ w := iInf₂_le w h

/-- The impossible proposition has rank `∞`. -/
@[simp]
theorem rank_empty (κ : W → ℕ∞) : rank κ ∅ = ⊤ := by simp [rank]

/-- The proposition that is true only in `w` has the rank of `w`. -/
@[simp]
theorem rank_singleton (κ : W → ℕ∞) (w : W) : rank κ {w} = κ w := by simp [rank]

/-- The rank of a disjunction is the lesser of the two ranks. -/
theorem rank_union (κ : W → ℕ∞) (A B : Set W) : rank κ (A ∪ B) = min (rank κ A) (rank κ B) :=
  iInf_union

/-- A weaker proposition has at most the same rank. -/
theorem rank_anti (κ : W → ℕ∞) (h : A ⊆ B) : rank κ B ≤ rank κ A :=
  le_rank.mpr fun _ hw => rank_le (h hw)

/-- Ranks are compatible with disjunctions of any size. -/
theorem rank_sUnion (κ : W → ℕ∞) (𝒜 : Set (Set W)) : rank κ (⋃₀ 𝒜) = ⨅ A ∈ 𝒜, rank κ A := by
  refine le_antisymm (le_iInf₂ fun A hA => rank_anti κ (Set.subset_sUnion_of_mem hA)) ?_
  refine le_rank.mpr fun w ⟨A, hA, hw⟩ => ?_
  exact (iInf₂_le A hA).trans (rank_le hw)

/-- The rank of a nonempty proposition is the rank of one of its worlds. -/
theorem exists_eq_rank (κ : W → ℕ∞) (h : A.Nonempty) : ∃ w ∈ A, κ w = rank κ A := by
  have := csInf_mem (h.image κ)
  rw [sInf_image] at this
  exact this

/-- The certain proposition has rank 0. -/
theorem IsRanking.rank_univ (h : IsRanking κ) : rank κ Set.univ = 0 :=
  let ⟨w, hw⟩ := h; nonpos_iff_eq_zero.mp (hw ▸ rank_le (Set.mem_univ w))

/-- The ranks of propositions satisfy the laws of a ranking function. -/
theorem IsRanking.isRankingFunction (h : IsRanking κ) : IsRankingFunction (rank κ) :=
  ⟨h.rank_univ, rank_empty κ, rank_union κ⟩

/-- On a finite set of worlds the laws characterise the ranks of propositions. -/
theorem isRankingFunction_iff [Finite W] {ϱ : Set W → ℕ∞} :
    IsRankingFunction ϱ ↔ ∃ κ, IsRanking κ ∧ ϱ = rank κ := by
  refine ⟨fun h => ?_, fun ⟨κ, hκ, h⟩ => h ▸ hκ.isRankingFunction⟩
  have key (A : Set W) : ϱ A = rank (fun w => ϱ {w}) A := by
    induction A, A.toFinite using Set.Finite.induction_on with
    | empty => rw [h.empty, rank_empty]
    | insert _ _ ih => rw [Set.insert_eq, h.union, ih, rank_union, rank_singleton]
  refine ⟨fun w => ϱ {w}, ?_, funext key⟩
  have hu := h.univ
  rw [key] at hu
  have hne : (Set.univ : Set W).Nonempty := by
    by_contra h'
    rw [Set.not_nonempty_iff_eq_empty] at h'
    simp [h'] at hu
  obtain ⟨w, -, hw⟩ := exists_eq_rank (fun w => ϱ {w}) hne
  exact ⟨w, hw.trans hu⟩

/-- On an infinite set there are functions that satisfy the laws, but do not come from ranks of
worlds: let the infinite sets have rank 0, and the nonempty finite ones rank 1. -/
theorem exists_isRankingFunction_ne_rank :
    ∃ ϱ : Set ℕ → ℕ∞, IsRankingFunction ϱ ∧ ∀ κ, ϱ ≠ rank κ := by
  classical
  let ϱ (A : Set ℕ) : ℕ∞ := if A = ∅ then ⊤ else if A.Finite then 1 else 0
  have hϱ₁ (n : ℕ) : ϱ {n} = 1 := by simp [ϱ]
  have hϱ₀ : ϱ Set.univ = 0 := by simp [ϱ, Set.infinite_univ.not_finite, Set.univ_nonempty.ne_empty]
  refine ⟨ϱ, ⟨hϱ₀, by simp [ϱ], fun A B => ?_⟩, fun κ h => ?_⟩
  · rcases eq_or_ne A ∅ with rfl | hA
    · simp [ϱ]
    · rcases eq_or_ne B ∅ with rfl | hB
      · simp [ϱ]
      · have hAB : A ∪ B ≠ ∅ := fun h => hA (Set.union_empty_iff.mp h).1
        by_cases h₁ : A.Finite <;> by_cases h₂ : B.Finite <;>
          simp [ϱ, hA, hB, hAB, h₁, h₂, Set.finite_union]
  · obtain ⟨n, -, hn⟩ := exists_eq_rank κ (Set.univ_nonempty (α := ℕ))
    have := hϱ₁ n
    rw [h, rank_singleton, hn, ← h, hϱ₀] at this
    exact zero_ne_one this

/-! ### Belief -/

/-- `A` is believed: its negation is disbelieved to a positive degree. -/
def Believes (κ : W → ℕ∞) (A : Set W) : Prop := 0 < rank κ Aᶜ

/-- What is believed is what holds in all worlds of rank 0. -/
theorem believes_iff : Believes κ A ↔ {w | κ w = 0} ⊆ A := by
  rw [Believes, ← not_iff_not, not_lt, nonpos_iff_eq_zero, Set.not_subset]
  constructor
  · intro h
    have hne : Aᶜ.Nonempty := by
      by_contra h'
      rw [Set.not_nonempty_iff_eq_empty] at h'
      simp [h'] at h
    obtain ⟨w, hw, hw'⟩ := exists_eq_rank κ hne
    exact ⟨w, hw'.trans h, hw⟩
  · rintro ⟨w, hw, hwA⟩
    exact nonpos_iff_eq_zero.mp ((rank_le (Set.mem_compl hwA)).trans_eq hw)

/-- Beliefs are closed under consequences. -/
theorem Believes.mono (h : Believes κ A) (hAB : A ⊆ B) : Believes κ B :=
  believes_iff.mpr ((believes_iff.mp h).trans hAB)

/-- Beliefs are closed under conjunctions of any size. -/
theorem believes_sInter {𝒜 : Set (Set W)} : Believes κ (⋂₀ 𝒜) ↔ ∀ A ∈ 𝒜, Believes κ A := by
  simp only [believes_iff, Set.subset_sInter_iff]

/-- Beliefs are consistent. -/
theorem IsRanking.not_believes_empty (h : IsRanking κ) : ¬ Believes κ ∅ := fun h' =>
  let ⟨_, hw⟩ := h; believes_iff.mp h' hw

/-- Of a proposition and its negation at least one has rank 0. -/
theorem IsRanking.min_rank_compl (h : IsRanking κ) (A : Set W) :
    min (rank κ A) (rank κ Aᶜ) = 0 := by
  rw [← rank_union, Set.union_compl_self, h.rank_univ]

/-! ### Conditioning -/

/-- The rank of `A` given `B`: `κ(A | B) = κ(A ∩ B) - κ(B)`. In `ℕ∞` one has `∞ - ∞ = 0`; the
theorems assume that `B` has finite rank where this matters. -/
noncomputable def condRank (κ : W → ℕ∞) (A B : Set W) : ℕ∞ := rank κ (A ∩ B) - rank κ B

open Classical in
/-- Conditioning on `B`: the worlds outside of `B` get rank `∞`, and the ranks in `B` are lowered
until the least of them is 0. -/
noncomputable def given (κ : W → ℕ∞) (B : Set W) (w : W) : ℕ∞ :=
  if w ∈ B then κ w - rank κ B else ⊤

private theorem rank_image_sub {κ' : W → ℕ∞} {n : ℕ∞} (hn : n ≠ ⊤)
    (h : ∀ w ∈ A, κ' w = κ w - n) : rank κ' A = rank κ A - n := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · lift n to ℕ using hn
    simp
  · refine le_antisymm ?_ (le_rank.mpr fun w hw => ?_)
    · obtain ⟨w, hw, hw'⟩ := exists_eq_rank κ hA
      rw [← hw', ← h w hw]
      exact rank_le hw
    · rw [h w hw]
      exact tsub_le_tsub_right (rank_le hw) n

/-- The ranks after conditioning are the conditional ranks. -/
theorem rank_given (hB : rank κ B ≠ ⊤) (A : Set W) : rank (given κ B) A = condRank κ A B := by
  have h₁ : rank (given κ B) A = rank (given κ B) (A ∩ B) := by
    refine le_antisymm (rank_anti _ Set.inter_subset_left) (le_rank.mpr fun w hw => ?_)
    by_cases hwB : w ∈ B
    · exact rank_le ⟨hw, hwB⟩
    · simp [given, hwB]
  rw [h₁, condRank]
  exact rank_image_sub hB fun w hw => ite_eq_left hw.2

/-- Conditioning on a proposition of finite rank gives a ranking function. -/
theorem isRanking_given (hB : rank κ B ≠ ⊤) : IsRanking (given κ B) := by
  have hne : B.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hB
  obtain ⟨w, hw, hw'⟩ := exists_eq_rank κ hne
  exact ⟨w, by simp [given, hw, hw']⟩

/-- The **product rule**: `κ(A ∩ B) = κ(A | B) + κ(B)`. -/
theorem rank_inter (κ : W → ℕ∞) (A B : Set W) :
    rank κ (A ∩ B) = condRank κ A B + rank κ B :=
  (tsub_add_cancel_of_le (rank_anti κ Set.inter_subset_right)).symm

/-- The counterpart of the law of **total probability**. -/
theorem rank_eq_min (κ : W → ℕ∞) (A B : Set W) :
    rank κ A = min (condRank κ A B + rank κ B) (condRank κ A Bᶜ + rank κ Bᶜ) := by
  rw [← rank_inter, ← rank_inter, ← rank_union, Set.inter_union_compl]

/-- The counterpart of **Bayes' theorem**: `κ(A | B) + κ(B) = κ(B | A) + κ(A)`. -/
theorem condRank_add_comm (κ : W → ℕ∞) (A B : Set W) :
    condRank κ A B + rank κ B = condRank κ B A + rank κ A := by
  rw [← rank_inter, ← rank_inter, Set.inter_comm]

/-- After conditioning on `B` one believes what holds in the least disbelieved worlds of `B`. -/
theorem believes_given_iff :
    Believes (given κ B) A ↔ ∀ w ∈ B, κ w = rank κ B → w ∈ A := by
  rw [believes_iff]
  refine forall_congr' fun w => ?_
  by_cases hw : w ∈ B
  · have : given κ B w = 0 ↔ κ w = rank κ B := by
      rw [given, ite_eq_left hw, tsub_eq_zero_iff_le]
      exact ⟨fun h => le_antisymm h (rank_le hw), le_of_eq⟩
    simp [this, hw]
  · simp [given, hw]

/-- If the negation of `B` is not believed, then old beliefs are kept when one learns `B`. -/
theorem Believes.given (hA : Believes κ A) (hB : ¬ Believes κ Bᶜ) : Believes (given κ B) A := by
  rw [Believes, compl_compl, not_lt, nonpos_iff_eq_zero] at hB
  rw [believes_given_iff, hB]
  exact fun w _ hw => believes_iff.mp hA hw

open Classical in
/-- Spohn's `A → n` conditioning: the ranks inside `A` and inside `Aᶜ` are shifted so that `A` gets
rank 0 and `Aᶜ` gets rank `n`. This is the counterpart of Jeffrey's conditioning. -/
noncomputable def shift (κ : W → ℕ∞) (A : Set W) (n : ℕ∞) (w : W) : ℕ∞ :=
  if w ∈ A then κ w - rank κ A else n + (κ w - rank κ Aᶜ)

/-- After `A → n` conditioning the rank of `A` is 0. -/
theorem rank_shift (hA : rank κ A ≠ ⊤) (n : ℕ∞) : rank (shift κ A n) A = 0 := by
  rw [rank_image_sub (κ' := shift κ A n) hA fun w hw => ite_eq_left hw, tsub_self]

private theorem rank_shift_of_subset (hA : rank κ Aᶜ ≠ ⊤) (n : ℕ∞) (hB : B ⊆ Aᶜ) :
    rank (shift κ A n) B = n + (rank κ B - rank κ Aᶜ) := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · lift rank κ Aᶜ to ℕ using hA with k
    simp
  · refine le_antisymm ?_ (le_rank.mpr fun w hw => ?_)
    · obtain ⟨w, hw, hw'⟩ := exists_eq_rank κ hne
      refine (rank_le hw).trans_eq ?_
      rw [shift, ite_eq_right (hB hw), hw']
    · rw [shift, ite_eq_right (hB hw)]
      gcongr
      exact rank_le hw

/-- After `A → n` conditioning the rank of the negation of `A` is `n`. -/
theorem rank_shift_compl (hA : rank κ Aᶜ ≠ ⊤) (n : ℕ∞) : rank (shift κ A n) Aᶜ = n := by
  rw [rank_shift_of_subset hA n subset_rfl, tsub_self, add_zero]

/-- `A → n` conditioning gives a ranking function. -/
theorem isRanking_shift (hA : rank κ A ≠ ⊤) (n : ℕ∞) : IsRanking (shift κ A n) := by
  have hne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hA
  obtain ⟨w, -, hw⟩ := exists_eq_rank (shift κ A n) hne
  exact ⟨w, hw.trans (rank_shift hA n)⟩

/-- `A → n` conditioning does not change the ranks conditional on `A`. -/
theorem condRank_shift (hA : rank κ A ≠ ⊤) (n : ℕ∞) (B : Set W) :
    condRank (shift κ A n) B A = condRank κ B A := by
  rw [condRank, rank_shift hA, tsub_zero, condRank]
  exact rank_image_sub hA fun w hw => ite_eq_left hw.2

/-- For finite `n`, `A → n` conditioning does not change the ranks conditional on the negation of
`A` either. -/
theorem condRank_shift_compl (hA : rank κ Aᶜ ≠ ⊤) {n : ℕ∞} (hn : n ≠ ⊤) (B : Set W) :
    condRank (shift κ A n) B Aᶜ = condRank κ B Aᶜ := by
  rw [condRank, rank_shift_compl hA, rank_shift_of_subset hA n Set.inter_subset_right, condRank]
  exact (ENat.addLECancellable_of_ne_top hn).add_tsub_cancel_left

/-- **`A → n` conditioning can be undone**: if `A` had rank 0, conditioning again with the old rank
of its negation gives back the old ranks. -/
theorem shift_shift (hA : rank κ A = 0) (hA' : rank κ Aᶜ ≠ ⊤) {n : ℕ∞} (hn : n ≠ ⊤) :
    shift (shift κ A n) A (rank κ Aᶜ) = κ := by
  have h0 : rank κ A ≠ ⊤ := by simp [hA]
  ext1 w
  by_cases hw : w ∈ A
  · rw [shift, ite_eq_left hw, rank_shift h0, shift, ite_eq_left hw, hA, tsub_zero, tsub_zero]
  · rw [shift, ite_eq_right hw, rank_shift_compl hA', shift, ite_eq_right hw,
      (ENat.addLECancellable_of_ne_top hn).add_tsub_cancel_left,
      add_tsub_cancel_of_le (rank_le (Set.mem_compl hw))]

/-! ### Ranks and possibility -/

section Weight

variable {K : Type*} [Field K]

/-- The number `cⁿ`, and `0` for `n = ∞`. -/
def weight (c : K) : ℕ∞ → K
  | ⊤ => 0
  | (n : ℕ) => c ^ n

@[simp] theorem weight_top (c : K) : weight c ⊤ = 0 := rfl

@[simp] theorem weight_natCast (c : K) (n : ℕ) : weight c n = c ^ n := rfl

@[simp] theorem weight_zero (c : K) : weight c 0 = 1 := pow_zero c

/-- Sums of ranks become products. -/
theorem weight_add (c : K) (n k : ℕ∞) : weight c (n + k) = weight c n * weight c k := by
  induction n using ENat.recTopCoe with
  | top => simp
  | coe n =>
    induction k using ENat.recTopCoe with
    | top => simp
    | coe k => rw [← Nat.cast_add, weight_natCast, pow_add, weight_natCast, weight_natCast]

variable [LinearOrder K] [IsStrictOrderedRing K] {c : K}

/-- A greater rank means a smaller weight. -/
theorem weight_strictAnti (h₀ : 0 < c) (h₁ : c < 1) : StrictAnti (weight c) := by
  intro n k h
  induction n using ENat.recTopCoe with
  | top => exact absurd h not_top_lt
  | coe n =>
    induction k using ENat.recTopCoe with
    | top => simpa using pow_pos h₀ n
    | coe k => simpa using pow_lt_pow_right_of_lt_one₀ h₀ h₁ (Nat.cast_lt.mp h)

variable [Fintype W] [DecidableEq W]

/-- **Ranks are possibilities on a logarithmic scale**: if `κ` is a ranking function on a finite
set, then `A ↦ c ^ κ(A)` is a possibility measure. -/
theorem isPossibility_weight_rank (h₀ : 0 < c) (h₁ : c < 1) (hκ : IsRanking κ) :
    IsPossibility fun A : Finset W => weight c (rank κ A) where
  empty := by simp
  univ := by simp [hκ.rank_univ]
  union A B := by
    rw [Finset.coe_union, rank_union]
    exact (weight_strictAnti h₀ h₁).antitone.map_min

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Dempster's conditioning of ranks**: if the plausibility function of `m` is `c ^ κ(·)`, then
conditioning `m` on `E` by Dempster's rule and conditioning the ranks on `E` have the same
result. -/
theorem pl_condition_eq_weight (h₀ : c ≠ 0) {m : Finset W → K} (hm : ∑ A, m A = 1)
    (h : ∀ A : Finset W, pl m A = weight c (rank κ A)) {E : Finset W}
    (hE : rank κ (E : Set W) ≠ ⊤) (A : Finset W) :
    pl (condition m E) A = weight c (rank (given κ E) A) := by
  have hne : weight c (rank κ (E : Set W)) ≠ 0 := by
    lift rank κ (E : Set W) to ℕ using hE with k
    simpa using pow_ne_zero k h₀
  rw [pl_condition hm, h, h, rank_given hE, div_eq_iff hne, ← weight_add, ← rank_inter,
    Finset.coe_inter]

/-- There is such a mass function for every ranking function on a finite set, and it is
consonant. -/
theorem exists_isMass_pl_eq_weight (h₀ : 0 < c) (h₁ : c < 1) (hκ : IsRanking κ) :
    ∃ m : Finset W → K, IsMass m ∧ Consonant m ∧ ∀ A : Finset W, pl m A = weight c (rank κ A) := by
  obtain ⟨m, hm, hc, h⟩ :=
    isPossibility_iff_exists_consonant.mp (isPossibility_weight_rank h₀ h₁ hκ)
  exact ⟨m, hm, hc, fun A => congrFun h A⟩

/-- Under this correspondence the believed propositions are those with a positive degree of
belief. -/
theorem believes_iff_bel_pos (h₀ : 0 < c) (h₁ : c < 1) {m : Finset W → K} (hm : IsMass m)
    (h : ∀ A : Finset W, pl m A = weight c (rank κ A)) (A : Finset W) :
    Believes κ (A : Set W) ↔ 0 < bel m A := by
  rw [hm.bel_eq, h, sub_pos, Finset.coe_compl, ← weight_zero c,
    (weight_strictAnti h₀ h₁).lt_iff_gt, Believes]

end Weight

end BeliefFunctions
