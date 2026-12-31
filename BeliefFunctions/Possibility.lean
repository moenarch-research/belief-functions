/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BeliefFunctions.Moebius
public import Mathlib.Data.Finset.Max

/-!
# Possibility and necessity as consonant belief functions

A *possibility measure* gives a union the greater of the two values, a *necessity measure* gives an
intersection the smaller one (Zadeh; Dubois and Prade). The two are dual.

A mass function is *consonant* if its focal sets are nested: of any two, one contains the other.

* `isPossibility_iff`: possibility measures are given by their values on points.
* `consonant_iff_isNecessity`, `consonant_iff_isPossibility`: a mass function is consonant iff its
  belief function is a necessity measure, iff its plausibility function is a possibility measure.
* `isNecessity_iff`: every necessity measure is the belief function of a consonant mass function.
  So the necessity measures on a finite frame are exactly the consonant belief functions.

## References

* L. A. Zadeh, *Fuzzy sets as a basis for a theory of possibility*, Fuzzy Sets and Systems 1 (1978)
* G. Shafer, *A Mathematical Theory of Evidence* (1976)
* D. Dubois and H. Prade, *Possibility Theory* (1988)
-/

@[expose] public section

namespace BeliefFunctions

open Finset

variable {Ω K : Type*} [Fintype Ω] [DecidableEq Ω] [Field K] [LinearOrder K]

/-- A possibility measure. -/
structure IsPossibility (P : Finset Ω → K) : Prop where
  /-- The impossible proposition has possibility 0. -/
  empty : P ∅ = 0
  /-- The frame contains the answer. -/
  univ : P univ = 1
  /-- A disjunction is as possible as the more possible of its parts. -/
  union : ∀ A B, P (A ∪ B) = max (P A) (P B)

/-- A necessity measure. -/
structure IsNecessity (N : Finset Ω → K) : Prop where
  /-- The impossible proposition has necessity 0. -/
  empty : N ∅ = 0
  /-- The certain proposition has necessity 1. -/
  univ : N univ = 1
  /-- A conjunction is as necessary as the less necessary of its parts. -/
  inter : ∀ A B, N (A ∩ B) = min (N A) (N B)

omit [Fintype Ω] [DecidableEq Ω] in
/-- Any two focal sets are nested. -/
def Consonant (m : Finset Ω → K) : Prop := ∀ A B, m A ≠ 0 → m B ≠ 0 → A ⊆ B ∨ B ⊆ A

/-- The possibility measure with the values `π` on the points: the maximum over the set. -/
def possibility (π : Ω → K) (A : Finset Ω) : K := if h : A.Nonempty then A.sup' h π else 0

namespace IsPossibility

variable {P : Finset Ω → K}

/-- A weaker proposition is at least as possible. -/
theorem mono (h : IsPossibility P) : Monotone P := fun A B hAB => by
  have := h.union A B
  rw [union_eq_right.mpr hAB] at this
  exact this ▸ le_max_left _ _

/-- No degree of possibility is negative. -/
theorem nonneg (h : IsPossibility P) (A : Finset Ω) : 0 ≤ P A := h.empty ▸ h.mono (empty_subset A)

/-- No degree of possibility is greater than 1. -/
theorem le_one (h : IsPossibility P) (A : Finset Ω) : P A ≤ 1 := h.univ ▸ h.mono (subset_univ A)

/-- Of a proposition and its negation at least one is fully possible. -/
theorem eq_one_or_compl (h : IsPossibility P) (A : Finset Ω) : P A = 1 ∨ P Aᶜ = 1 := by
  have := h.union A Aᶜ
  rw [union_compl, h.univ] at this
  rcases max_choice (P A) (P Aᶜ) with h' | h' <;> simp [this, h']

/-- The possibility of a proposition is the greatest possibility of one of its points. -/
theorem eq_possibility (h : IsPossibility P) : P = possibility fun ω => P {ω} := by
  ext A
  induction A using Finset.induction_on with
  | empty => simp [possibility, h.empty]
  | insert a s ha ih =>
    rw [insert_eq, h.union, ih]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [possibility, h.nonneg {a}]
    · rw [← insert_eq, possibility, possibility, dite_eq_left hs,
        dite_eq_left (insert_nonempty a s), sup'_insert hs]

end IsPossibility

/-- Possibility measures correspond to functions on the points with values in `[0, 1]` that take the
value 1. -/
theorem isPossibility_iff {P : Finset Ω → K} [IsStrictOrderedRing K] : IsPossibility P ↔
    ∃ π : Ω → K, 0 ≤ π ∧ (∀ ω, π ω ≤ 1) ∧ (∃ ω, π ω = 1) ∧ P = possibility π := by
  constructor
  · intro h
    refine ⟨fun ω => P {ω}, fun ω => h.nonneg _, fun ω => h.le_one _, ?_, h.eq_possibility⟩
    have hu := h.univ
    have hne : (univ : Finset Ω).Nonempty := by
      by_contra h'
      rw [not_nonempty_iff_eq_empty] at h'
      rw [h', h.empty] at hu
      exact zero_ne_one hu
    rw [h.eq_possibility, possibility, dite_eq_left hne] at hu
    obtain ⟨ω, -, hω⟩ := exists_mem_eq_sup' hne fun ω => P {ω}
    exact ⟨ω, hω.symm.trans hu⟩
  · rintro ⟨π, h₀, h₁, ⟨ω, hω⟩, rfl⟩
    refine ⟨by simp [possibility], ?_, fun A B => ?_⟩
    · have hne : (univ : Finset Ω).Nonempty := ⟨ω, mem_univ ω⟩
      rw [possibility, dite_eq_left hne]
      exact le_antisymm (sup'_le _ _ fun ω _ => h₁ ω) (hω ▸ le_sup' π (mem_univ ω))
    · have hnn (A : Finset Ω) : 0 ≤ possibility π A := by
        unfold possibility
        split_ifs with hA
        · obtain ⟨a, ha⟩ := hA
          exact (h₀ a).trans (le_sup' π ha)
        · exact le_rfl
      rcases A.eq_empty_or_nonempty with rfl | hA
      · rw [empty_union]
        exact (max_eq_right (by simpa [possibility] using hnn B)).symm
      · rcases B.eq_empty_or_nonempty with rfl | hB
        · rw [union_empty]
          exact (max_eq_left (by simpa [possibility] using hnn A)).symm
        · rw [possibility, possibility, possibility, dite_eq_left hA, dite_eq_left hB,
            dite_eq_left (hA.mono subset_union_left), sup'_union hA hB]

/-! ### Duality -/

variable [IsStrictOrderedRing K]

private theorem min_one_sub (a b : K) : min (1 - a) (1 - b) = 1 - max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

/-- `N(A) = 1 - P(Aᶜ)` is a necessity measure iff `P` is a possibility measure. -/
theorem isNecessity_dual_iff {P : Finset Ω → K} :
    IsNecessity (fun A => 1 - P Aᶜ) ↔ IsPossibility P := by
  constructor
  · intro h
    have h₁ := h.empty
    have h₂ := h.univ
    simp only [compl_empty, compl_univ] at h₁ h₂
    refine ⟨by linarith, by linarith, fun A B => ?_⟩
    have := h.inter Aᶜ Bᶜ
    simp only [compl_inter, compl_compl] at this
    rw [min_one_sub] at this
    linarith
  · intro h
    refine ⟨by simp [h.univ], by simp [h.empty], fun A B => ?_⟩
    simp only [compl_inter]
    rw [h.union, min_one_sub]

/-! ### Consonant mass functions -/

omit [Fintype Ω] in
/-- For nested focal sets the belief in a conjunction is the lesser of the two beliefs. -/
theorem Consonant.bel_inter {m : Finset Ω → K} (hm : 0 ≤ m) (h : Consonant m) (A B : Finset Ω) :
    bel m (A ∩ B) = min (bel m A) (bel m B) := by
  have hmono {C D : Finset Ω} (hCD : C ⊆ D) : bel m C ≤ bel m D :=
    sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hCD) fun B _ _ => hm B
  have key {C D : Finset Ω} (hCD : ∀ F ⊆ C, m F ≠ 0 → F ⊆ D) : bel m C ≤ bel m (C ∩ D) := by
    unfold bel
    rw [← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun F hF => ?_) fun F _ _ => hm F
    obtain ⟨hF, hF'⟩ := mem_filter.mp hF
    exact mem_powerset.mpr (subset_inter (mem_powerset.mp hF) (hCD F (mem_powerset.mp hF) hF'))
  refine le_antisymm (le_min (hmono inter_subset_left) (hmono inter_subset_right)) ?_
  by_cases hA : ∀ F ⊆ A, m F ≠ 0 → F ⊆ B
  · exact (min_le_left _ _).trans (key hA)
  · push Not at hA
    obtain ⟨F, hFA, hF, hFB⟩ := hA
    refine (min_le_right _ _).trans ?_
    rw [inter_comm]
    refine key fun G hGB hG => ?_
    rcases h F G hF hG with h' | h'
    · exact absurd (h'.trans hGB) hFB
    · exact h'.trans hFA

/-- **Consonance and necessity**: the focal sets are nested iff the belief function is a necessity
measure. -/
theorem consonant_iff_isNecessity {m : Finset Ω → K} (hm : IsMass m) :
    Consonant m ↔ IsNecessity (bel m) := by
  refine ⟨fun h => ⟨hm.bel_empty, hm.bel_univ, h.bel_inter hm.nonneg⟩, fun h A B hA hB => ?_⟩
  by_contra hAB
  rw [not_or] at hAB
  have key {C D : Finset Ω} (hC : m C ≠ 0) (hCD : ¬ C ⊆ D) : bel m (C ∩ D) < bel m C := by
    refine sum_lt_sum_of_subset (powerset_mono.mpr inter_subset_left) (mem_powerset_self C) ?_
      (lt_of_le_of_ne (hm.nonneg C) hC.symm) fun B _ _ => hm.nonneg B
    simp only [mem_powerset, subset_inter_iff, not_and]
    exact fun _ => hCD
  have := h.inter A B
  rcases min_choice (bel m A) (bel m B) with h' | h'
  · exact (key hA hAB.1).ne (this.trans h')
  · exact (key hB hAB.2).ne (by rw [inter_comm, this, h'])

/-- **Consonance and possibility**: the focal sets are nested iff the plausibility function is a
possibility measure. -/
theorem consonant_iff_isPossibility {m : Finset Ω → K} (hm : IsMass m) :
    Consonant m ↔ IsPossibility (pl m) := by
  rw [consonant_iff_isNecessity hm, ← isNecessity_dual_iff]
  simp only [← hm.bel_eq]

/-- A necessity measure satisfies inclusion and exclusion with the maximum in place of the union:
the maximum of the values, as an alternating sum of the minima. -/
theorem IsNecessity.sum_inf {N : Finset Ω → K} (h : IsNecessity N) {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) (A : ι → Finset Ω) :
    ∑ I ∈ s.powerset.erase ∅, (-1) ^ (#I + 1) * N (I.inf A) = s.sup' hs fun i => N (A i) := by
  induction hs using Finset.Nonempty.cons_induction generalizing A with
  | singleton a =>
    have : ({a} : Finset ι).powerset.erase ∅ = {{a}} := by
      ext I
      simp only [mem_erase, mem_powerset, subset_singleton_iff, mem_singleton]
      constructor
      · rintro ⟨h₀, h₁ | h₁⟩
        exacts [absurd h₁ h₀, h₁]
      · rintro rfl
        exact ⟨(singleton_nonempty a).ne_empty, .inr rfl⟩
    simp [this]
  | cons a s ha hs ih =>
    have hdisj : Disjoint (s.powerset.erase ∅) (s.powerset.image (insert a)) := by
      rw [disjoint_left]
      intro I hI hI'
      obtain ⟨J, -, rfl⟩ := mem_image.mp hI'
      exact ha (mem_powerset.mp (mem_of_mem_erase hI) (mem_insert_self a J))
    have hsplit : (insert a s).powerset.erase ∅ =
        s.powerset.erase ∅ ∪ s.powerset.image (insert a) := by
      rw [powerset_insert, erase_union_distrib, erase_eq_of_notMem (s := s.powerset.image _)]
      simp [(insert_nonempty _ _).ne_empty]
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ι)) := by
      intro I hI J hJ hIJ
      have hI := fun h => ha (mem_powerset.mp hI h)
      have hJ := fun h => ha (mem_powerset.mp hJ h)
      rw [← erase_insert hI, ← erase_insert hJ, hIJ]
    have hcut {I : Finset ι} (hI : I ≠ ∅) : A a ∩ I.inf A = I.inf fun i => A a ∩ A i := by
      obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hI
      ext ω
      simp only [mem_inter, mem_inf_iff]
      exact ⟨fun h j hj => ⟨h.1, h.2 j hj⟩, fun h => ⟨(h i hi).1, fun j hj => (h j hj).2⟩⟩
    have hrest : ∑ I ∈ s.powerset, (-1) ^ (#(insert a I) + 1) * N ((insert a I).inf A) =
        N (A a) - s.sup' hs fun i => min (N (A a)) (N (A i)) := by
      rw [← sum_erase_add _ _ (empty_mem_powerset s)]
      have := ih fun i => A a ∩ A i
      simp only [h.inter] at this
      rw [← this, ← sub_eq_zero]
      simp only [insert_empty, card_singleton, inf_singleton]
      have h₂ : ∑ I ∈ s.powerset.erase ∅, (-1) ^ (#(insert a I) + 1) * N ((insert a I).inf A) =
          - ∑ I ∈ s.powerset.erase ∅, (-1) ^ (#I + 1) * N (I.inf fun i => A a ∩ A i) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun I hI => ?_
        obtain ⟨hI₀, hI⟩ := mem_erase.mp hI
        rw [card_insert_of_notMem fun h => ha (mem_powerset.mp hI h), inf_insert, ← hcut hI₀,
          pow_succ, mul_neg_one, neg_mul]
      rw [h₂]
      ring
    have hmin : (s.sup' hs fun i => min (N (A a)) (N (A i))) =
        min (N (A a)) (s.sup' hs fun i => N (A i)) := (sup'_inf_distrib_left hs _ _).symm
    simp only [cons_eq_insert]
    rw [hsplit, sum_union hdisj, sum_image hinj, hrest, ih, hmin, sup'_insert hs]
    have := min_add_max (N (A a)) (s.sup' hs fun i => N (A i))
    linarith

/-- A necessity measure satisfies the conditions for a belief function. -/
theorem IsNecessity.isBelief {N : Finset Ω → K} (h : IsNecessity N) : IsBelief N := by
  have hmono : Monotone N := fun A B hAB => by
    have := h.inter A B
    rw [inter_eq_left.mpr hAB] at this
    exact this ▸ min_le_right _ _
  refine ⟨fun A => h.empty.symm.trans_le (hmono (empty_subset A)), h.empty, h.univ,
    fun n A hn => ?_⟩
  have : NeZero n := ⟨by omega⟩
  rw [h.sum_inf univ_nonempty]
  exact sup'_le _ _ fun i hi => hmono (le_sup (f := A) hi)

/-- **Necessity measures are the consonant belief functions.** -/
theorem isNecessity_iff {N : Finset Ω → K} :
    IsNecessity N ↔ ∃ m, IsMass m ∧ Consonant m ∧ bel m = N := by
  constructor
  · intro h
    obtain ⟨m, hm, rfl⟩ := isBelief_iff.mp h.isBelief
    exact ⟨m, hm, (consonant_iff_isNecessity hm).mpr h, rfl⟩
  · rintro ⟨m, hm, hc, rfl⟩
    exact (consonant_iff_isNecessity hm).mp hc

/-- Possibility measures are the plausibility functions of consonant mass functions. -/
theorem isPossibility_iff_exists_consonant {P : Finset Ω → K} :
    IsPossibility P ↔ ∃ m, IsMass m ∧ Consonant m ∧ pl m = P := by
  constructor
  · intro h
    obtain ⟨m, hm, hc, hN⟩ := isNecessity_iff.mp (isNecessity_dual_iff.mpr h)
    refine ⟨m, hm, hc, funext fun A => ?_⟩
    simp only [hm.pl_eq, hN, compl_compl, sub_sub_cancel]
  · rintro ⟨m, hm, hc, rfl⟩
    exact (consonant_iff_isPossibility hm).mp hc

end BeliefFunctions
