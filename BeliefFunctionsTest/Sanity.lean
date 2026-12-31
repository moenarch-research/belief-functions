/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BeliefFunctions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Sanity checks: positive and negative instances of the definitions, models that meet the
hypotheses of the main theorems, and examples that show that hypotheses are needed. -/

namespace BeliefFunctionsTest.Sanity

open BeliefFunctions Finset

/-! ### Mass functions -/

example : IsMass (logical {0, 1} : Finset (Fin 3) → ℚ) := isMass_logical (insert_nonempty _ _)

/-- Mass on the empty set is not allowed. -/
example : ¬ IsMass (logical ∅ : Finset (Fin 2) → ℚ) := fun h => by simpa [logical] using h.empty

/-- Negative masses are not allowed, even if all belief is between 0 and 1. -/
def negative (A : Finset (Fin 2)) : ℚ := if A = univ then -1 else if A = ∅ then 0 else 1

example : negative ∅ = 0 ∧ ∑ A, negative A = 1 ∧ ∀ A, 0 ≤ bel negative A ∧ bel negative A ≤ 1 := by
  decide +kernel

example : ¬ IsMass negative := fun h => by
  have := h.nonneg univ
  revert this
  decide +kernel

/-- Belief sums over subsets, plausibility over sets that meet, commonality over supersets. -/
example : (fun A => (bel (logical {0, 1}) A, pl (logical {0, 1}) A, com (logical {0, 1}) A))
      ({0} : Finset (Fin 3)) = ((0, 1, 1) : ℚ × ℚ × ℚ) ∧
    (fun A => (bel (logical {0, 1}) A, pl (logical {0, 1}) A, com (logical {0, 1}) A))
      ({0, 2} : Finset (Fin 3)) = ((0, 1, 0) : ℚ × ℚ × ℚ) ∧
    (fun A => (bel (logical {0, 1}) A, pl (logical {0, 1}) A, com (logical {0, 1}) A))
      (univ : Finset (Fin 3)) = ((1, 1, 0) : ℚ × ℚ × ℚ) := by decide +kernel

/-- Belief is not additive in general. -/
example : bel (logical univ : Finset (Fin 2) → ℚ) {0} +
      bel (logical univ : Finset (Fin 2) → ℚ) {0}ᶜ = 0 ∧
    ¬ Bayesian (logical univ : Finset (Fin 2) → ℚ) := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have := h univ (by decide +kernel)
  revert this
  decide

example : Bayesian (ofProb ![1 / 4, 3 / 4] : Finset (Fin 2) → ℚ) := bayesian_ofProb _

example : ofProb (![1 / 4, 3 / 4] : Fin 2 → ℚ) {1} = 3 / 4 ∧
    ofProb (![1 / 4, 3 / 4] : Fin 2 → ℚ) univ = 0 := by decide +kernel

/-! ### Total monotonicity -/

/-- The function with the value 1/2 on the pairs of a frame with three points, 0 on the points, and
1 on the frame. -/
def pairs (A : Finset (Fin 3)) : ℚ := if #A = 2 then 1 / 2 else if #A = 3 then 1 else 0

/-- It satisfies the inequality of inclusion and exclusion for any two sets. -/
example : ∀ A B, pairs A + pairs B ≤ pairs (A ∪ B) + pairs (A ∩ B) := by decide +kernel

/-- But it is not a belief function, since the inequality fails for the three pairs. -/
example : ¬ IsBelief pairs ∧ ¬ TotallyMonotone pairs := by
  have h : ¬ TotallyMonotone pairs := fun h => by
    have := h 3 ![{0, 1}, {0, 2}, {1, 2}] (by norm_num)
    revert this
    decide +kernel
  exact ⟨fun h' => h h'.totallyMonotone, h⟩

/-- **It is the lower envelope of three probabilities.** So the converse of
`isLeast_prob_credal` is false. -/
example : ∀ A, IsLeast ((prob · A) '' {![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]})
    (pairs A) := by
  have key : ∀ A, (prob ![1 / 2, 1 / 2, 0] A = pairs A ∨ prob ![1 / 2, 0, 1 / 2] A = pairs A ∨
      prob ![0, 1 / 2, 1 / 2] A = pairs A) ∧ pairs A ≤ prob ![1 / 2, 1 / 2, 0] A ∧
      pairs A ≤ prob ![1 / 2, 0, 1 / 2] A ∧ pairs A ≤ prob ![0, 1 / 2, 1 / 2] A := by
    decide +kernel
  intro A
  obtain ⟨h, h₁, h₂, h₃⟩ := key A
  constructor
  · rcases h with h | h | h
    exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr (.inl rfl), h⟩, ⟨_, .inr (.inr rfl), h⟩]
  · rintro _ ⟨p, rfl | rfl | rfl, rfl⟩
    exacts [h₁, h₂, h₃]

/-- A function on a frame with two points with a negative value. -/
def debt (A : Finset (Fin 2)) : ℚ := if A = {0} then -1 else if A = {1} ∨ A = univ then 1 else 0

/-- It is totally monotone, with the right values on the empty set and on the frame. So `nonneg`
cannot be left out of `IsBelief`. The function is `bel m` for a function `m` with one negative
value, on a singleton. -/
theorem totallyMonotone_debt : TotallyMonotone debt ∧ debt ∅ = 0 ∧ debt univ = 1 ∧
    ¬ IsBelief debt := by
  refine ⟨fun n A hn => ?_, by decide +kernel, by decide +kernel, fun h => ?_⟩
  · -- `debt` is `prob p` for the signed weights `p = (-1, 1)`, up to the value on the frame.
    have hm : ∀ B, 0 ≤ (fun B => moebius debt B + 2 * logical {0} B) B := by decide +kernel
    have h₁ := sum_bel_inf_le (s := univ) (m := fun B => moebius debt B + 2 * logical {0} B)
      hm A
    have hb (B : Finset (Fin 2)) : bel (fun B => moebius debt B + 2 * logical {0} B) B =
        debt B + 2 * (if 0 ∈ B then 1 else 0) := by
      revert B; decide +kernel
    have h₂ : ∑ I ∈ (univ : Finset (Fin n)).powerset.erase ∅, (-1 : ℚ) ^ (#I + 1) *
        (if 0 ∈ I.inf A then 1 else 0) = if 0 ∈ univ.sup A then 1 else 0 := by
      have h₃ : ∑ I ∈ (univ : Finset (Fin n)).powerset.erase ∅, (-1 : ℚ) ^ (#I + 1) *
          (if 0 ∈ I.inf A then 1 else 0) =
          ∑ I ∈ ({i | 0 ∈ A i} : Finset (Fin n)).powerset.erase ∅, (-1 : ℚ) ^ (#I + 1) := by
        simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext I
        simp [mem_inf_iff, subset_iff]
      rw [h₃, sum_powerset_erase_neg_one_pow]
      by_cases h : ∃ i, 0 ∈ A i
      · rw [ite_eq_right, ite_eq_left]
        · simpa [mem_sup] using h
        · obtain ⟨i, hi⟩ := h
          exact fun h' => by simpa [h'] using (mem_filter.mpr ⟨mem_univ i, hi⟩ :
            i ∈ ({i | 0 ∈ A i} : Finset (Fin n)))
      · rw [ite_eq_left, ite_eq_right]
        · simpa [mem_sup] using h
        · simpa [filter_eq_empty_iff] using h
    simp only [hb, mul_add, sum_add_distrib] at h₁
    simp only [mul_left_comm _ (2 : ℚ), ← mul_sum, h₂] at h₁
    linarith
  · have := h.nonneg {0}
    revert this
    decide +kernel

/-- The hypotheses of `isBelief_iff` can be met. -/
example : IsBelief (bel (logical univ : Finset (Fin 3) → ℚ)) :=
  (isMass_logical univ_nonempty).isBelief

/-! ### Dempster's rule -/

/-- Two certainties that exclude each other cannot be combined. -/
example : conflict (logical {0}) (logical {1} : Finset (Fin 2) → ℚ) = 1 ∧
    ¬ IsMass (combine (logical {0}) (logical {1} : Finset (Fin 2) → ℚ)) := by
  have h : conflict (logical {0}) (logical {1} : Finset (Fin 2) → ℚ) = 1 := by decide +kernel
  exact ⟨h, fun h' => (isMass_combine_iff (isMass_logical (singleton_nonempty _))
    (isMass_logical (singleton_nonempty _))).mp h' h⟩

/-- Without the scaling, commonality functions multiply; with it, the product has to be divided. -/
example : com (combine (zadeh (0 : Fin 3) 1 (1 / 2 : ℚ)) (zadeh 2 1 (1 / 2))) {1} = 1 ∧
    com (zadeh (0 : Fin 3) 1 (1 / 2 : ℚ)) {1} * com (zadeh (2 : Fin 3) 1 (1 / 2 : ℚ)) {1} =
      1 / 4 := by
  decide +kernel

/-- `com_combine` needs a nonempty set. -/
example : com (combine (zadeh (0 : Fin 3) 1 (1 / 2 : ℚ)) (zadeh 2 1 (1 / 2))) ∅ = 1 ∧
    com (zadeh (0 : Fin 3) 1 (1 / 2 : ℚ)) ∅ * com (zadeh (2 : Fin 3) 1 (1 / 2 : ℚ)) ∅ /
      (1 - conflict (zadeh (0 : Fin 3) 1 (1 / 2 : ℚ)) (zadeh 2 1 (1 / 2))) = 4 := by
  decide +kernel

/-- `combine_zadeh` needs `ε ≠ 0`: without a common answer the conflict is total. -/
example : combine (zadeh (0 : Fin 3) 1 (0 : ℚ)) (zadeh 2 1 0) = 0 := by decide +kernel

/-! ### Conditioning -/

/-- Conditioning on something that is entirely implausible does not give a mass function. -/
example : pl (logical {0} : Finset (Fin 2) → ℚ) {1} = 0 ∧
    condition (logical {0} : Finset (Fin 2) → ℚ) {1} = 0 := by decide +kernel

/-- One can condition on something that is not believed at all. -/
example : bel (logical univ : Finset (Fin 2) → ℚ) {1} = 0 ∧
    bel (condition (logical univ : Finset (Fin 2) → ℚ) {1}) {1} = 1 := by decide +kernel

/-- The belief after conditioning is not `Bel(A ∩ E) / Bel(E)`. -/
example : bel (condition (zadeh (0 : Fin 3) 1 (1 / 2 : ℚ)) {0, 2}) {0} = 1 ∧
    bel (condition (logical {0, 1} : Finset (Fin 3) → ℚ) {0, 2}) {0} = 1 ∧
    bel (logical {0, 1} : Finset (Fin 3) → ℚ) {0, 2} = 0 := by decide +kernel

/-! ### Possibility -/

/-- A probability that is not certain is not a possibility measure. -/
example : ¬ IsPossibility (prob (![1 / 2, 1 / 2] : Fin 2 → ℚ)) := fun h => by
  have := h.union {0} {1}
  revert this
  decide +kernel

example : IsPossibility (possibility (![1, 1 / 2] : Fin 2 → ℚ)) :=
  isPossibility_iff.mpr ⟨_, by rw [Pi.le_def]; decide +kernel, by decide +kernel, ⟨0, rfl⟩, rfl⟩

/-- The greatest value has to be 1. -/
example : ¬ IsPossibility (possibility (![1 / 3, 1 / 2] : Fin 2 → ℚ)) := fun h => by
  have := h.univ
  revert this
  decide +kernel

example : ¬ Consonant (ofProb ![1 / 2, 1 / 2] : Finset (Fin 2) → ℚ) := by
  unfold Consonant
  decide +kernel

/-- A necessity measure: "0" is necessary to the degree 1/2, and "1" not at all. -/
example : IsNecessity (fun A : Finset (Fin 2) => if A = univ then (1 : ℚ) else
    if A = {0} then 1 / 2 else 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A probability that is not certain is not a necessity measure: the intersection of `{0}` and
`{1}` has not the lesser one of the probabilities 1/2 and 1/2. For the same reason the possibility
measure that finds both points fully possible is not a necessity measure. -/
example : ¬ IsNecessity (prob (![1 / 2, 1 / 2] : Fin 2 → ℚ)) ∧
    ¬ IsNecessity (possibility (![1, 1] : Fin 2 → ℚ)) := by
  constructor <;> intro h <;> have := h.inter {0} {1} <;> revert this <;> decide +kernel

/-! ### Handing out the masses -/

/-- The set with both points gives 1/4 to the point 0 and 3/4 to the point 1. The empty set may be
treated in any way. -/
example : IsAllocation (fun B : Finset (Fin 2) => if B = univ then ![1 / 4, 3 / 4] else
    if B = {0} then ![1, 0] else if B = {1} then ![0, 1] else (![5, -7] : Fin 2 → ℚ)) := by
  intro B
  revert B
  have h : ∀ B : Finset (Fin 2), B.Nonempty → (∀ ω, 0 ≤ (if B = univ then ![1 / 4, 3 / 4] else
      if B = {0} then ![1, 0] else if B = {1} then ![0, 1] else (![5, -7] : Fin 2 → ℚ)) ω) ∧
      ∑ ω, (if B = univ then ![1 / 4, 3 / 4] else if B = {0} then ![1, 0] else
        if B = {1} then ![0, 1] else (![5, -7] : Fin 2 → ℚ)) ω = 1 ∧
      ∀ ω ∉ B, (if B = univ then ![1 / 4, 3 / 4] else if B = {0} then ![1, 0] else
        if B = {1} then ![0, 1] else (![5, -7] : Fin 2 → ℚ)) ω = 0 := by decide +kernel
  exact fun B hB => ⟨⟨(h B hB).1, (h B hB).2.1⟩, (h B hB).2.2⟩

/-- Three ways to fail: a mass goes to a point outside of its set, a part of it is lost, or a point
gets a negative share. -/
example : ¬ IsAllocation (dirac fun _ => 0 : Finset (Fin 2) → Fin 2 → ℚ) ∧
    ¬ IsAllocation (fun B ω => if ω ∈ B then 1 / 2 else 0 : Finset (Fin 2) → Fin 2 → ℚ) ∧
    ¬ IsAllocation (fun B => if B = univ then ![2, -1] else fun ω => if ω ∈ B then 1 else 0 :
      Finset (Fin 2) → Fin 2 → ℚ) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h {1} (by decide)).2 0 (by decide)
    revert this; decide +kernel
  · have := (h {1} (by decide)).1.sum_eq_one
    revert this; decide +kernel
  · have := (h univ (by decide)).1.nonneg 1
    revert this; decide +kernel

/-- Ellsberg's urn: one third of the balls are red (0), the others are black (1) or yellow (2). -/
def ellsberg (A : Finset (Fin 3)) : ℚ := if A = {0} then 1 / 3 else if A = {1, 2} then 2 / 3 else 0

/-- In this urn the mass 2/3 of "black or yellow" can go to black or to yellow. This gives the
two extreme distributions of the credal set. The equal division is in the middle. -/
example : allocate (dirac fun B => if B = {0} then 0 else 1) ellsberg = ![1 / 3, 2 / 3, 0] ∧
    allocate (dirac fun B => if B = {0} then 0 else 2) ellsberg = ![1 / 3, 0, 2 / 3] ∧
    allocate equalShares ellsberg = ![1 / 3, 1 / 3, 1 / 3] := by decide +kernel

/-! ### Ranking functions -/

/-- The laws of ranking functions hold for the function that rules out nothing but the empty
proposition. This is the ranking with rank 0 for all worlds. -/
example : IsRankingFunction (fun A : Set ℕ => open Classical in if A = ∅ then ⊤ else 0) ∧
    (fun A : Set ℕ => open Classical in if A = ∅ then ⊤ else 0) = rank (fun _ : ℕ => 0) := by
  constructor
  · refine ⟨by simp, by simp, fun A B => ?_⟩
    by_cases hA : A = ∅ <;> by_cases hB : B = ∅ <;> simp [hA, hB]
  · ext1 A
    rcases A.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simp
    · rw [ite_eq_right (Set.nonempty_of_mem hw).ne_empty]
      exact (nonpos_iff_eq_zero.1 (rank_le (κ := fun _ : ℕ => 0) hw)).symm

/-- Each of the three laws can fail alone: with rank 1 for everything the certain proposition is
disbelieved; with rank 0 for everything the empty proposition is not; and if only the certain
proposition has rank 0, a disjunction can have a lesser rank than both of its parts. -/
example : ¬ IsRankingFunction (fun A : Set (Fin 2) => open Classical in if A = ∅ then ⊤ else 1) ∧
    ¬ IsRankingFunction (fun _ : Set (Fin 2) => 0) ∧
    ¬ IsRankingFunction (fun A : Set (Fin 2) => open Classical in
      if A = ∅ then ⊤ else if A = Set.univ then 0 else 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.univ
    simp at this
  · exact ENat.zero_ne_top h.empty
  · have := h.union {0} {1}
    have h₁ : ({0} ∪ {1} : Set (Fin 2)) = Set.univ := by ext w; fin_cases w <;> simp
    have h₂ : ({0} : Set (Fin 2)) ≠ Set.univ := fun h => by
      simpa using (h ▸ Set.mem_univ 1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)))
    have h₃ : ({1} : Set (Fin 2)) ≠ Set.univ := fun h => by
      simpa using (h ▸ Set.mem_univ 0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)))
    simp [h₁, h₂, h₃] at this

/-- Not everything can be disbelieved. -/
example : ¬ IsRanking (fun _ : Fin 2 => 1) := fun ⟨_, h⟩ => one_ne_zero h

/-- The rank of a disjunction is the least rank, and of the empty proposition `∞`. -/
example : rank ![0, 3, 5] {1, 2} = 3 ∧ rank ![0, 3, 5] (∅ : Set (Fin 3)) = ⊤ := by
  rw [Set.insert_eq, rank_union, rank_singleton, rank_singleton, rank_empty]
  decide

/-- With two worlds of rank 0 neither is believed. -/
example : ¬ Believes (![0, 0] : Fin 2 → ℕ∞) {0} ∧ ¬ Believes (![0, 0] : Fin 2 → ℕ∞) {1} := by
  simp only [believes_iff, Set.not_subset]
  exact ⟨⟨1, by simp, by simp⟩, ⟨0, by simp, by simp⟩⟩

/-- `rank_given` needs a condition of finite rank: a condition of rank `∞` makes nothing
impossible inside of itself, but the empty proposition still has rank `∞`. -/
example : rank (given (![0, ⊤] : Fin 2 → ℕ∞) {1}) ∅ = ⊤ ∧
    condRank (![0, ⊤] : Fin 2 → ℕ∞) ∅ {1} = 0 := by
  constructor
  · simp
  · simp [condRank]

/-- `A → n` conditioning on a world of rank 0, with `n = 2`. -/
example : shift (![0, 5] : Fin 2 → ℕ∞) {0} 2 1 = 2 ∧ shift (![0, 5] : Fin 2 → ℕ∞) {0} 2 0 = 0 := by
  have : ({0}ᶜ : Set (Fin 2)) = {1} := by ext w; fin_cases w <;> simp
  constructor
  · rw [shift, ite_eq_right (by simp), this, rank_singleton, tsub_self, add_zero]
  · rw [shift, ite_eq_left (by simp), rank_singleton, tsub_self]

example : weight (1 / 2 : ℚ) 3 = 1 / 8 ∧ weight (1 / 2 : ℚ) ⊤ = 0 :=
  ⟨(weight_natCast (1 / 2 : ℚ) 3).trans (by norm_num), weight_top _⟩

end BeliefFunctionsTest.Sanity
