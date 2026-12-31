/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BeliefFunctions.Moebius
public import Mathlib.Tactic.FieldSimp

/-!
# Dempster's rule of combination

Two mass functions that rest on independent evidence are combined by intersecting their focal sets
and multiplying the masses. Mass that falls on the empty set is *conflict*. It is removed, and the
rest is scaled up to 1.

* `conj m₁ m₂`: the sums of products before scaling, the *conjunctive rule* of Smets.
* `conflict m₁ m₂`: the mass on the empty set.
* `combine m₁ m₂`: Dempster's rule. It gives a mass function iff the conflict is not 1
  (`isMass_combine_iff`), which means that some focal set of `m₁` meets a focal set of `m₂`
  (`conflict_ne_one_iff`). If the conflict is 1, then `combine m₁ m₂` is the zero function, by
  Lean's division by zero.
* `combine_comm`, `combine_assoc`: the rule is commutative and associative. Associativity needs no
  assumption about conflict, since both sides are the zero function if one of them is.
* `combine_vacuous`: the vacuous mass function is neutral.
* `com_conj`, `com_combine`: commonality functions multiply, up to the scaling factor.
* `combine_zadeh`: Zadeh's example.

That the two bodies of evidence are independent is an assumption of the rule. It is not expressed
here.

## References

* A. P. Dempster, *Upper and lower probabilities induced by a multivalued mapping*, Annals of
  Mathematical Statistics 38 (1967)
* G. Shafer, *A Mathematical Theory of Evidence* (1976)
* L. A. Zadeh, *On the Validity of Dempster's Rule of Combination of Evidence*, memorandum
  UCB/ERL M79/24, Berkeley (1979)
-/

@[expose] public section

namespace BeliefFunctions

open Finset

variable {Ω K : Type*} [Fintype Ω] [DecidableEq Ω] [Field K]

/-- The conjunctive rule: products of masses, collected on the intersections. The result may have
mass on the empty set. -/
def conj (m₁ m₂ : Finset Ω → K) (A : Finset Ω) : K :=
  ∑ p : Finset Ω × Finset Ω with p.1 ∩ p.2 = A, m₁ p.1 * m₂ p.2

/-- The degree of conflict: the mass of the pairs of sets that exclude each other. -/
def conflict (m₁ m₂ : Finset Ω → K) : K :=
  ∑ p : Finset Ω × Finset Ω with p.1 ∩ p.2 = ∅, m₁ p.1 * m₂ p.2

/-- **Dempster's rule of combination**. -/
def combine (m₁ m₂ : Finset Ω → K) (A : Finset Ω) : K :=
  if A = ∅ then 0 else conj m₁ m₂ A / (1 - conflict m₁ m₂)

/-- The conjunctive rule puts the conflict on the empty set. -/
theorem conj_empty (m₁ m₂ : Finset Ω → K) : conj m₁ m₂ ∅ = conflict m₁ m₂ := rfl

/-- Dempster's rule leaves no mass on the empty set. -/
@[simp]
theorem combine_empty (m₁ m₂ : Finset Ω → K) : combine m₁ m₂ ∅ = 0 := ite_eq_left rfl

theorem combine_of_nonempty (m₁ m₂ : Finset Ω → K) {A : Finset Ω} (hA : A.Nonempty) :
    combine m₁ m₂ A = conj m₁ m₂ A / (1 - conflict m₁ m₂) := ite_eq_right hA.ne_empty

/-! ### The conjunctive rule -/

/-- The mass that `conj m₁ m₂` gives to the sets with a property. -/
theorem sum_conj_mul (m₁ m₂ : Finset Ω → K) (f : Finset Ω → K) :
    ∑ A, conj m₁ m₂ A * f A = ∑ B, ∑ C, m₁ B * m₂ C * f (B ∩ C) := by
  simp only [conj, sum_mul, sum_filter]
  rw [sum_comm, ← Fintype.sum_prod_type' fun B C => m₁ B * m₂ C * f (B ∩ C)]
  refine sum_congr rfl fun p _ => ?_
  simp [ite_mul]

/-- The commonality functions multiply under the conjunctive rule. -/
theorem com_conj (m₁ m₂ : Finset Ω → K) (A : Finset Ω) :
    com (conj m₁ m₂) A = com m₁ A * com m₂ A := by
  have := sum_conj_mul m₁ m₂ fun B => if A ⊆ B then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [com_eq_sum_ite, this, com_eq_sum_ite, com_eq_sum_ite, sum_mul_sum]
  refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
  by_cases hB : A ⊆ B <;> by_cases hC : A ⊆ C <;> simp [subset_inter_iff, hB, hC]

/-- The conjunctive rule is commutative. -/
theorem conj_comm (m₁ m₂ : Finset Ω → K) : conj m₁ m₂ = conj m₂ m₁ :=
  com_injective <| funext fun A => by rw [com_conj, com_conj, mul_comm]

/-- The conjunctive rule is associative. -/
theorem conj_assoc (m₁ m₂ m₃ : Finset Ω → K) :
    conj (conj m₁ m₂) m₃ = conj m₁ (conj m₂ m₃) :=
  com_injective <| funext fun A => by simp only [com_conj, mul_assoc]

/-- The vacuous mass function is neutral. -/
@[simp]
theorem conj_vacuous (m : Finset Ω → K) : conj m (logical univ) = m :=
  com_injective <| funext fun A => by simp [com_conj, com_logical]

/-- Two certainties combine to the certainty of the intersection, which may be empty. -/
theorem conj_logical (A B : Finset Ω) :
    conj (logical A) (logical B) = (logical (A ∩ B) : Finset Ω → K) :=
  com_injective <| funext fun C => by
    simp only [com_conj, com_logical, subset_inter_iff]
    by_cases hA : C ⊆ A <;> by_cases hB : C ⊆ B <;> simp [hA, hB]

/-- The conjunctive rule multiplies the total masses. -/
theorem sum_conj (m₁ m₂ : Finset Ω → K) : ∑ A, conj m₁ m₂ A = (∑ A, m₁ A) * ∑ A, m₂ A := by
  rw [← com_empty, com_conj, com_empty, com_empty]

/-- The conflict does not depend on the order of the two mass functions. -/
theorem conflict_comm (m₁ m₂ : Finset Ω → K) : conflict m₁ m₂ = conflict m₂ m₁ := by
  rw [← conj_empty, conj_comm, conj_empty]

/-! ### Dempster's rule -/

/-- Dempster's rule is commutative. -/
theorem combine_comm (m₁ m₂ : Finset Ω → K) : combine m₁ m₂ = combine m₂ m₁ := by
  ext A
  rw [combine, combine, conj_comm, conflict_comm]

/-- What is left after the conflict is removed. -/
theorem one_sub_conflict {m₁ m₂ : Finset Ω → K} (h₁ : ∑ A, m₁ A = 1) (h₂ : ∑ A, m₂ A = 1) :
    1 - conflict m₁ m₂ = ∑ A ∈ univ.erase ∅, conj m₁ m₂ A := by
  rw [sub_eq_iff_eq_add, ← conj_empty, sum_erase_add _ _ (mem_univ _), sum_conj, h₁, h₂, one_mul]

/-- After scaling, the masses add up to 1 again. -/
theorem sum_combine {m₁ m₂ : Finset Ω → K} (h₁ : ∑ A, m₁ A = 1) (h₂ : ∑ A, m₂ A = 1)
    (h : conflict m₁ m₂ ≠ 1) : ∑ A, combine m₁ m₂ A = 1 := by
  rw [← sum_erase_add _ _ (mem_univ ∅), combine_empty, add_zero,
    sum_congr rfl fun A hA => combine_of_nonempty _ _ (ne_empty_iff_nonempty.mp
      (ne_of_mem_erase hA)), ← sum_div,
    ← one_sub_conflict h₁ h₂]
  exact div_self (sub_ne_zero.mpr h.symm)

/-- Up to the scaling factor, Dempster's rule multiplies commonality functions. The empty set is
an exception: the commonality of `∅` is 1 for every mass function. -/
theorem com_combine (m₁ m₂ : Finset Ω → K) {A : Finset Ω} (hA : A.Nonempty) :
    com (combine m₁ m₂) A = com m₁ A * com m₂ A / (1 - conflict m₁ m₂) := by
  rw [← com_conj, com, com, sum_div]
  refine sum_congr rfl fun B hB => combine_of_nonempty _ _ (hA.mono (mem_filter.mp hB).2)

/-- On single answers the plausibilities multiply, up to the scaling factor. -/
theorem pl_combine_singleton (m₁ m₂ : Finset Ω → K) (ω : Ω) :
    pl (combine m₁ m₂) {ω} = pl m₁ {ω} * pl m₂ {ω} / (1 - conflict m₁ m₂) := by
  simp only [← com_singleton, com_combine m₁ m₂ (singleton_nonempty ω)]

variable [LinearOrder K] [IsStrictOrderedRing K]

section Nonneg

/-- The conjunctive rule gives no negative masses. -/
theorem conj_nonneg {m₁ m₂ : Finset Ω → K} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) : 0 ≤ conj m₁ m₂ :=
  fun _ => sum_nonneg fun p _ => mul_nonneg (h₁ p.1) (h₂ p.2)

variable {m₁ m₂ m₃ : Finset Ω → K}

/-- The conflict is a number between 0 and 1. -/
theorem IsMass.conflict_mem_Icc (h₁ : IsMass m₁) (h₂ : IsMass m₂) :
    conflict m₁ m₂ ∈ Set.Icc 0 1 := by
  refine ⟨conj_nonneg h₁.nonneg h₂.nonneg ∅, sub_nonneg.mp ?_⟩
  rw [one_sub_conflict h₁.sum_eq_one h₂.sum_eq_one]
  exact sum_nonneg fun A _ => conj_nonneg h₁.nonneg h₂.nonneg A

/-- The conflict is total iff no focal set of the first mass function meets one of the second. -/
theorem conflict_ne_one_iff (h₁ : IsMass m₁) (h₂ : IsMass m₂) :
    conflict m₁ m₂ ≠ 1 ↔ ∃ B C, m₁ B ≠ 0 ∧ m₂ C ≠ 0 ∧ (B ∩ C).Nonempty := by
  rw [← sub_ne_zero.trans ne_comm, one_sub_conflict h₁.sum_eq_one h₂.sum_eq_one]
  constructor
  · intro h
    obtain ⟨A, hA, hne⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨p, hp, hp'⟩ := exists_ne_zero_of_sum_ne_zero hne
    refine ⟨p.1, p.2, left_ne_zero_of_mul hp', right_ne_zero_of_mul hp', ?_⟩
    rw [(mem_filter.mp hp).2]
    exact ne_empty_iff_nonempty.mp (ne_of_mem_erase hA)
  · rintro ⟨B, C, hB, hC, hBC⟩
    refine ne_of_gt ?_
    have hpos : 0 < conj m₁ m₂ (B ∩ C) := by
      refine lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (h₁.nonneg B) hB.symm)
        (lt_of_le_of_ne (h₂.nonneg C) hC.symm)) ?_
      exact single_le_sum (f := fun p : Finset Ω × Finset Ω => m₁ p.1 * m₂ p.2)
        (fun p _ => mul_nonneg (h₁.nonneg p.1) (h₂.nonneg p.2)) (a := (B, C)) (by simp)
    exact hpos.trans_le (single_le_sum (fun A _ => conj_nonneg h₁.nonneg h₂.nonneg A)
      (mem_erase.mpr ⟨hBC.ne_empty, mem_univ _⟩))

/-- Dempster's rule gives a mass function, unless the two are in total conflict. -/
theorem IsMass.combine (h₁ : IsMass m₁) (h₂ : IsMass m₂) (h : conflict m₁ m₂ ≠ 1) :
    IsMass (combine m₁ m₂) where
  nonneg A := by
    unfold BeliefFunctions.combine
    split
    · exact le_rfl
    · exact div_nonneg (conj_nonneg h₁.nonneg h₂.nonneg A)
        (sub_nonneg.mpr (h₁.conflict_mem_Icc h₂).2)
  empty := combine_empty _ _
  sum_eq_one := sum_combine h₁.sum_eq_one h₂.sum_eq_one h

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- In total conflict the formula divides by zero, and the result is the zero function. -/
theorem combine_eq_zero (h : conflict m₁ m₂ = 1) : combine m₁ m₂ = 0 := by
  ext A
  simp [combine, h]

/-- **When two mass functions can be combined**: iff they are not in total conflict. -/
theorem isMass_combine_iff (h₁ : IsMass m₁) (h₂ : IsMass m₂) :
    IsMass (combine m₁ m₂) ↔ conflict m₁ m₂ ≠ 1 := by
  refine ⟨fun h hc => ?_, h₁.combine h₂⟩
  simpa [combine_eq_zero hc] using h.sum_eq_one

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The vacuous mass function is neutral for Dempster's rule. -/
theorem combine_vacuous {m : Finset Ω → K} (h : m ∅ = 0) : combine m (logical univ) = m := by
  ext A
  rcases eq_or_ne A ∅ with rfl | hA
  · simp [h]
  · rw [combine, ite_eq_right hA, ← conj_empty, conj_vacuous, h, sub_zero, div_one]

/-- Combining certainties gives the certainty of both. -/
theorem combine_logical {A B : Finset Ω} (h : (A ∩ B).Nonempty) :
    combine (logical A) (logical B) = (logical (A ∩ B) : Finset Ω → K) := by
  ext C
  rcases eq_or_ne C ∅ with rfl | hC
  · rw [combine_empty, (isMass_logical h).empty]
  · rw [combine, ite_eq_right hC, ← conj_empty, conj_logical, (isMass_logical h).empty, sub_zero,
      div_one]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If one of two mass functions is Bayesian, then so is the combination. -/
theorem Bayesian.combine (h : Bayesian m₁) (m₂ : Finset Ω → K) : Bayesian (combine m₁ m₂) := by
  intro A hA
  have hne : A.Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty] at h'
    exact hA (h' ▸ combine_empty _ _)
  rw [combine_of_nonempty _ _ hne] at hA
  obtain ⟨p, hp, hp'⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp hA).1
  obtain ⟨-, rfl⟩ := mem_filter.mp hp
  refine le_antisymm ?_ hne.card_pos
  exact (card_le_card inter_subset_left).trans_eq (h _ (left_ne_zero_of_mul hp'))

/-- Scaling the first factor and removing its conflict does not change the result: for masses `a`
that are not negative, combining the scaled masses gives the scaled combination. -/
private theorem scale_conj (h₃ : IsMass m₃) (h₁ : IsMass m₁) (h₂ : IsMass m₂) (A : Finset Ω)
    (hA : A.Nonempty) : combine (combine m₁ m₂) m₃ A =
      conj (conj m₁ m₂) m₃ A / ∑ B ∈ univ.erase ∅, conj (conj m₁ m₂) m₃ B := by
  set c := 1 - conflict m₁ m₂ with hc
  have key (B : Finset Ω) (hB : B.Nonempty) :
      conj (combine m₁ m₂) m₃ B = conj (conj m₁ m₂) m₃ B / c := by
    unfold conj
    rw [sum_div]
    refine sum_congr rfl fun p hp => ?_
    have hp₁ : p.1.Nonempty := (hB.mono (by rw [← (mem_filter.mp hp).2]; exact inter_subset_left))
    rw [combine_of_nonempty _ _ hp₁, conj]
    ring
  by_cases h0 : conflict m₁ m₂ = 1
  · have hz : conj (conj m₁ m₂) m₃ A = 0 := by
      refine sum_eq_zero fun p hp => ?_
      have hp₁ : p.1.Nonempty :=
        hA.mono (by rw [← (mem_filter.mp hp).2]; exact inter_subset_left)
      have hs := one_sub_conflict h₁.sum_eq_one h₂.sum_eq_one
      rw [h0, sub_self, eq_comm,
        sum_eq_zero_iff_of_nonneg fun B _ => conj_nonneg h₁.nonneg h₂.nonneg B] at hs
      rw [hs p.1 (mem_erase.mpr ⟨hp₁.ne_empty, mem_univ _⟩), zero_mul]
    rw [hz, zero_div, combine_eq_zero h0]
    simp [combine, conj]
  · have hm := h₁.combine h₂ h0
    have hc0 : c ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
    rw [combine_of_nonempty _ _ hA, one_sub_conflict hm.sum_eq_one h₃.sum_eq_one, key A hA,
      sum_congr rfl fun B hB => key B (ne_empty_iff_nonempty.mp (ne_of_mem_erase hB)), ← sum_div,
      div_div_div_cancel_right₀ hc0]

/-- **Dempster's rule is associative.** No assumption about conflict is needed: if the evidence is
in total conflict at some step, both sides are the zero function. -/
theorem combine_assoc (h₁ : IsMass m₁) (h₂ : IsMass m₂) (h₃ : IsMass m₃) :
    combine (combine m₁ m₂) m₃ = combine m₁ (combine m₂ m₃) := by
  ext A
  rcases eq_or_ne A ∅ with rfl | hA
  · simp
  · rw [combine_comm m₁ (combine m₂ m₃), scale_conj h₃ h₁ h₂ A (ne_empty_iff_nonempty.mp hA),
      scale_conj h₁ h₂ h₃ A (ne_empty_iff_nonempty.mp hA)]
    rw [conj_comm (conj m₂ m₃) m₁, conj_assoc]

end Nonneg

/-! ### Zadeh's example -/

/-- Two opinions agree that `b` is unlikely, and otherwise contradict each other: the first gives
`a` the probability `1 - ε`, the second gives `c` the probability `1 - ε`, and both give `b` the
probability `ε`. -/
def zadeh (a b : Ω) (ε : K) (A : Finset Ω) : K :=
  (1 - ε) * logical {a} A + ε * logical {b} A

/-- Each of the two opinions in Zadeh's example is a mass function. -/
theorem isMass_zadeh (a b : Ω) {ε : K} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) : IsMass (zadeh a b ε) where
  nonneg A := add_nonneg
    (mul_nonneg (sub_nonneg.mpr h₁) ((isMass_logical (singleton_nonempty a)).nonneg A))
    (mul_nonneg h₀ ((isMass_logical (singleton_nonempty b)).nonneg A))
  empty := by simp [zadeh, logical, (singleton_nonempty _).ne_empty.symm]
  sum_eq_one := by simp [zadeh, sum_add_distrib, logical]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Zadeh's example**: however small the common probability `ε` of `b` is, Dempster's rule makes
`b` certain, since it is the only answer that both opinions allow. For `ε = 0` the opinions are in
total conflict. -/
theorem combine_zadeh {a b c : Ω} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {ε : K} (hε : ε ≠ 0) :
    combine (zadeh a b ε) (zadeh c b ε) = logical {b} := by
  have hcom (x y : Ω) (A : Finset Ω) : com (zadeh x y ε) A =
      (1 - ε) * (if A ⊆ {x} then 1 else 0) + ε * (if A ⊆ {y} then 1 else 0) := by
    rw [← com_logical, ← com_logical]
    simp only [com, zadeh, sum_add_distrib, mul_sum]
  have hconj : conj (zadeh a b ε) (zadeh c b ε) =
      fun A => (1 - ε ^ 2) * logical ∅ A + ε ^ 2 * logical {b} A := by
    refine com_injective (funext fun A => ?_)
    have : com (fun A : Finset Ω => (1 - ε ^ 2) * logical ∅ A + ε ^ 2 * logical {b} A) A =
        (1 - ε ^ 2) * com (logical ∅) A + ε ^ 2 * com (logical {b}) A := by
      simp only [com, sum_add_distrib, mul_sum]
    rw [com_conj, hcom, hcom, this, com_logical, com_logical]
    rcases eq_or_ne A ∅ with rfl | hA
    · simp
    · simp only [subset_singleton_iff, hA, false_or, subset_empty]
      by_cases h₁ : A = {a}
      · subst h₁; simp [hab, hac]
      · by_cases h₂ : A = {b}
        · subst h₂; simp [hbc, h₁]; ring
        · simp [h₁, h₂]
  have hcf : 1 - conflict (zadeh a b ε) (zadeh c b ε) = ε ^ 2 := by
    rw [← conj_empty, hconj]
    simp [logical, (singleton_nonempty _).ne_empty.symm]
  ext A
  rcases eq_or_ne A ∅ with rfl | hA
  · simp [logical, (singleton_nonempty _).ne_empty.symm]
  · rw [combine, ite_eq_right hA, hcf, hconj]
    by_cases h : A = {b} <;> simp [logical, hA, hε, h]

end BeliefFunctions
