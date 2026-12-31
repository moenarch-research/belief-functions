/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BeliefFunctions.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Möbius inversion and total monotonicity

A mass function can be computed from its belief function, and also from its commonality function,
by Möbius inversion. We take the inversion from Mathlib's incidence algebras; `mu_finset` computes
the Möbius function of the subsets of a finite type.

A set function `f` is *totally monotone* if for any `n ≥ 2` sets
`f (A₁ ∪ … ∪ Aₙ) ≥ ∑ (-1)^(#I+1) f (⋂ i ∈ I, Aᵢ)`, where `I` runs over the nonempty sets of indices.
For a probability this holds with equality. `isBelief_iff` says that the belief functions, those of
the form `bel m`, are exactly the nonnegative and totally monotone functions `f` with `f ∅ = 0` and
`f univ = 1`. The mass function is unique (`bel_injective`).

Texts usually say that `f` has values in `[0, 1]`. This is not idle: `f` can be totally monotone
with `f ∅ = 0` and `f univ = 1` and still have a negative value. See the tests.

## References

* G. Shafer, *A Mathematical Theory of Evidence* (1976)
* T. Kerkvliet and R. Meester, *A Behavioral Interpretation of Belief Functions*, arXiv:1701.09142,
  § 1, for the definition and `isBelief_iff`
-/

@[expose] public section

namespace BeliefFunctions

open Finset IncidenceAlgebra

variable {Ω K : Type*} [DecidableEq Ω]

/-! ### Möbius inversion -/

/-- Signs cancel over the subsets of a nonempty set. -/
theorem sum_powerset_neg_one_pow {ι : Type*} [DecidableEq ι] [Ring K] (s : Finset ι) :
    ∑ t ∈ s.powerset, (-1 : K) ^ #t = if s = ∅ then 1 else 0 := by
  have := congrArg (Int.cast : ℤ → K) (sum_powerset_neg_one_pow_card (x := s))
  push_cast at this
  simpa [apply_ite] using this

/-- The sum over the nonempty subsets, with the signs of inclusion and exclusion. -/
theorem sum_powerset_erase_neg_one_pow {ι : Type*} [DecidableEq ι] [Ring K] (s : Finset ι) :
    ∑ t ∈ s.powerset.erase ∅, (-1 : K) ^ (#t + 1) = if s = ∅ then 0 else 1 := by
  have h := sum_erase_add _ (fun t => (-1 : K) ^ (#t + 1)) (empty_mem_powerset s)
  have h' : ∑ t ∈ s.powerset, (-1 : K) ^ (#t + 1) = -(if s = ∅ then 1 else 0) := by
    rw [← sum_powerset_neg_one_pow (K := K) s, ← sum_neg_distrib]
    exact sum_congr rfl fun t _ => by rw [pow_succ, mul_neg_one]
  rw [h'] at h
  split_ifs at h ⊢ with hs <;> simpa [add_eq_zero_iff_eq_neg] using h

/-- The **Möbius function** of the lattice of finite sets: `μ(A, B) = (-1)^#(B \ A)` if `A ⊆ B`. -/
theorem mu_finset [Ring K] (A B : Finset Ω) :
    mu K A B = if A ⊆ B then (-1) ^ #(B \ A) else 0 := by
  split_ifs with h
  · induction hn : #(B \ A) using Nat.strong_induction_on generalizing B with
    | _ n ih =>
      rcases eq_or_ne A B with rfl | hne
      · simp [← hn]
      rw [mu_eq_neg_sum_Ico_of_ne hne]
      have key : ∑ C ∈ Icc A B, (-1 : K) ^ #(C \ A) = 0 := by
        rw [Icc_eq_image_powerset h, sum_image]
        · have hD : B \ A ≠ ∅ := fun h' => hne (h.antisymm (sdiff_eq_empty_iff_subset.mp h'))
          have := sum_powerset_neg_one_pow (K := K) (B \ A)
          rw [ite_eq_right hD] at this
          rw [← this]
          refine sum_congr rfl fun C hC => ?_
          rw [union_sdiff_cancel_left]
          exact disjoint_of_subset_right (mem_powerset.mp hC) disjoint_sdiff
        · intro C hC D hD hCD
          have hC' := disjoint_of_subset_right (mem_powerset.mp hC) disjoint_sdiff
          have hD' := disjoint_of_subset_right (mem_powerset.mp hD) disjoint_sdiff
          simpa [union_sdiff_cancel_left hC', union_sdiff_cancel_left hD'] using
            congrArg (· \ A) hCD
      rw [← insert_right_Ico (show A ≤ B from h), sum_insert right_notMem_Ico, hn] at key
      rw [neg_eq_iff_add_eq_zero, ← key, add_comm]
      congr 1
      refine sum_congr rfl fun C hC => ?_
      obtain ⟨hAC, hCB⟩ := mem_Ico.mp hC
      refine ih _ ?_ C hAC rfl
      rw [← hn]
      refine card_lt_card ((ssubset_iff_subset_ne).mpr ⟨sdiff_subset_sdiff hCB.le le_rfl, ?_⟩)
      intro h'
      exact hCB.ne (by rw [← union_sdiff_of_subset hAC, h', union_sdiff_of_subset h])
  · exact apply_eq_zero_of_not_le h _

/-- The Möbius transform of a set function. For a belief function it gives the masses. -/
def moebius [Ring K] (f : Finset Ω → K) (A : Finset Ω) : K :=
  ∑ B ∈ A.powerset, (-1) ^ #(A \ B) * f B

/-- **Möbius inversion**: the mass function, computed from the belief function. -/
theorem moebius_bel [Ring K] (m : Finset Ω → K) : moebius (bel m) = m := by
  ext A
  rw [moebius_inversion_bot (𝕜 := K) m (bel m) (fun x => by rw [bel, Iic_eq_powerset]) A,
    Iic_eq_powerset, moebius]
  refine sum_congr rfl fun B hB => ?_
  rw [mu_finset, ite_eq_left (mem_powerset.mp hB)]

/-- A mass function is determined by its belief function. -/
theorem bel_injective [Ring K] : Function.Injective (bel : (Finset Ω → K) → Finset Ω → K) :=
  Function.LeftInverse.injective moebius_bel

/-- The other direction of Möbius inversion. Every set function has the form `bel m`, but `m` may
have negative values. -/
theorem bel_moebius [Ring K] (f : Finset Ω → K) : bel (moebius f) = f := by
  ext A
  simp only [bel, moebius]
  rw [sum_sigma', sum_nbij' (t := A.powerset.sigma fun B => (A \ B).powerset)
    (g := fun x => (-1) ^ #x.2 * f x.1) (fun x => ⟨x.2, x.1 \ x.2⟩) (fun x => ⟨x.1 ∪ x.2, x.1⟩)]
  · rw [sum_sigma, sum_eq_single A]
    · simp
    · intro B hB hne
      have hD : A \ B ≠ ∅ := fun h =>
        hne ((mem_powerset.mp hB).antisymm (sdiff_eq_empty_iff_subset.mp h))
      simp only [← sum_mul]
      rw [sum_powerset_neg_one_pow, ite_eq_right hD, zero_mul]
    · simp
  · simp only [mem_sigma, mem_powerset, and_imp, Sigma.forall]
    exact fun B C hB hC => ⟨hC.trans hB, sdiff_subset_sdiff hB le_rfl⟩
  · simp only [mem_sigma, mem_powerset, and_imp, Sigma.forall]
    exact fun B C hB hC => ⟨union_subset hB (hC.trans sdiff_subset), subset_union_left⟩
  · simp only [mem_sigma, mem_powerset, and_imp, Sigma.forall]
    exact fun B C hB hC => by simp [union_eq_right.mpr hC]
  · simp only [mem_sigma, mem_powerset, and_imp, Sigma.forall]
    intro B C hB hC
    simp [union_sdiff_cancel_left (disjoint_of_subset_right hC disjoint_sdiff)]
  · simp

/-- The mass function, computed from the commonality function. -/
theorem eq_sum_com [Fintype Ω] [Ring K] (m : Finset Ω → K) (A : Finset Ω) :
    m A = ∑ B with A ⊆ B, (-1) ^ #(B \ A) * com m B := by
  have h (C : Finset Ω) : Ici C = ({B | C ⊆ B} : Finset (Finset Ω)) := by ext; simp
  rw [moebius_inversion_top (𝕜 := K) m (com m) (fun x => by rw [com, h]) A, h]
  refine sum_congr rfl fun B hB => ?_
  rw [mu_finset, ite_eq_left (mem_filter.mp hB).2]

/-- A mass function is determined by its commonality function. -/
theorem com_injective [Fintype Ω] [Ring K] :
    Function.Injective (com : (Finset Ω → K) → Finset Ω → K) := fun m m' h => by
  ext A
  rw [eq_sum_com m, eq_sum_com m', h]

/-! ### Total monotonicity -/

variable [Fintype Ω]

/-- `I.inf A` is the intersection of the sets `A i` with `i ∈ I`. -/
theorem subset_inf_iff {ι : Type*} {I : Finset ι} {A : ι → Finset Ω} {B : Finset Ω} :
    B ⊆ I.inf A ↔ ∀ i ∈ I, B ⊆ A i := Finset.le_inf_iff

/-- A point lies in the intersection of the sets `A i` with `i ∈ I` iff it lies in each of them. -/
theorem mem_inf_iff {ι : Type*} {I : Finset ι} {A : ι → Finset Ω} {ω : Ω} :
    ω ∈ I.inf A ↔ ∀ i ∈ I, ω ∈ A i := by
  rw [← singleton_subset_iff, subset_inf_iff]
  simp only [singleton_subset_iff]

variable [Field K] [LinearOrder K]

/-- `f` is totally monotone, also called completely or infinitely monotone: the inequality of
inclusion and exclusion holds for any `n ≥ 2` sets. The sum runs over the nonempty sets `I` of
indices, and `I.inf A` is the intersection of the sets `A i` with `i ∈ I`. -/
def TotallyMonotone (f : Finset Ω → K) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Finset Ω), 2 ≤ n →
    ∑ I ∈ (univ : Finset (Fin n)).powerset.erase ∅, (-1) ^ (#I + 1) * f (I.inf A) ≤
      f (univ.sup A)

/-- The conditions that characterise belief functions. -/
structure IsBelief (f : Finset Ω → K) : Prop where
  /-- No degree of belief is negative. -/
  nonneg : 0 ≤ f
  /-- The impossible proposition is not believed at all. -/
  empty : f ∅ = 0
  /-- The certain proposition is fully believed. -/
  univ : f univ = 1
  /-- The inequalities of inclusion and exclusion. -/
  totallyMonotone : TotallyMonotone f

/-- The inequality of inclusion and exclusion for the belief function of nonnegative masses, for
any finite nonempty family. -/
theorem sum_bel_inf_le [IsStrictOrderedRing K] {ι : Type*} [DecidableEq ι] {m : Finset Ω → K}
    (hm : 0 ≤ m) {s : Finset ι} (A : ι → Finset Ω) :
    ∑ I ∈ s.powerset.erase ∅, (-1) ^ (#I + 1) * bel m (I.inf A) ≤ bel m (s.sup A) := by
  simp only [bel_eq_sum_ite, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun B _ => ?_
  have h₁ : ∑ I ∈ s.powerset.erase ∅, (-1) ^ (#I + 1) * (if B ⊆ I.inf A then m B else 0) =
      (∑ I ∈ ({i ∈ s | B ⊆ A i} : Finset ι).powerset.erase ∅, (-1) ^ (#I + 1)) * m B := by
    simp only [mul_ite, mul_zero, ← sum_filter, sum_mul]
    refine sum_congr ?_ fun _ _ => rfl
    ext I
    simp only [mem_filter, mem_erase, mem_powerset, subset_iff (s₂ := {i ∈ s | B ⊆ A i}),
      subset_inf_iff]
    constructor
    · exact fun h => ⟨h.1.1, fun i hi => ⟨h.1.2 hi, h.2 i hi⟩⟩
    · exact fun h => ⟨⟨h.1, fun i hi => (h.2 hi).1⟩, fun i hi => (h.2 hi).2⟩
  rw [h₁, sum_powerset_erase_neg_one_pow]
  split_ifs with h₀ h₂ h₂
  · simpa using hm B
  · simp
  · simp
  · obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp h₀
    obtain ⟨hi, hB⟩ := mem_filter.mp hi
    exact absurd (hB.trans (le_sup (f := A) hi)) h₂

variable [IsStrictOrderedRing K]

/-- The belief function of a mass function satisfies the conditions. -/
theorem IsMass.isBelief {m : Finset Ω → K} (hm : IsMass m) : IsBelief (bel m) where
  nonneg := hm.bel_nonneg
  empty := hm.bel_empty
  univ := hm.bel_univ
  totallyMonotone _ A _ := sum_bel_inf_le hm.nonneg A

omit [IsStrictOrderedRing K] in
/-- Totally monotone functions satisfy the inequality for families indexed by any finite set. -/
theorem TotallyMonotone.sum_le {f : Finset Ω → K} (hf : TotallyMonotone f) {ι : Type*}
    [DecidableEq ι] {s : Finset ι} (hs : 2 ≤ #s) (A : ι → Finset Ω) :
    ∑ I ∈ s.powerset.erase ∅, (-1) ^ (#I + 1) * f (I.inf A) ≤ f (s.sup A) := by
  let e : Fin #s ↪ ι := s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he : univ.map e = s := by
    ext i
    simp only [mem_map, mem_univ, true_and, e, Function.Embedding.trans_apply]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (s.equivFin.symm j).2, fun hi => ⟨s.equivFin ⟨i, hi⟩, by simp⟩⟩
  have := hf #s (A ∘ e) hs
  have h₂ : univ.sup (A ∘ e) = s.sup A := by rw [← sup_map, he]
  rw [h₂] at this
  refine le_trans (le_of_eq ?_) this
  symm
  refine sum_bij (fun I _ => I.map e) (fun I hI => ?_) (fun I _ J _ h => map_injective e h)
    (fun J hJ => ?_) fun I _ => by rw [card_map, inf_map]
  · simp only [mem_erase, ne_eq, mem_powerset, map_eq_empty] at hI ⊢
    exact ⟨hI.1, (map_subset_map.mpr (subset_univ I)).trans_eq he⟩
  · obtain ⟨hJ₀, hJ⟩ := mem_erase.mp hJ
    rw [mem_powerset, ← he, subset_map_iff] at hJ
    obtain ⟨I, hI, rfl⟩ := hJ
    exact ⟨I, by simpa using hJ₀, rfl⟩

/-- The masses of a function that satisfies the conditions are not negative. For a set `A` with at
least two elements, apply total monotonicity to the sets `A \ {a}` with `a ∈ A`. -/
theorem IsBelief.moebius_nonneg {f : Finset Ω → K} (hf : IsBelief f) (A : Finset Ω) :
    0 ≤ moebius f A := by
  rcases lt_or_ge #A 2 with hA | hA
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hA) with h | h
    · rw [card_eq_zero.mp h]
      simp [moebius, hf.empty]
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h
      have : ({a} : Finset Ω).powerset = {∅, {a}} := by ext; simp
      rw [moebius, this, sum_pair (singleton_nonempty a).ne_empty.symm]
      simpa [hf.empty] using hf.nonneg {a}
  · have hsup : A.sup (fun a => A.erase a) = A := by
      refine le_antisymm (Finset.sup_le fun a _ => erase_subset a A) fun a ha => ?_
      obtain ⟨b, hb, hab⟩ := exists_mem_ne (one_lt_card_iff_nontrivial.mpr
        (one_lt_card_iff_nontrivial.mp hA) : 1 < #A) a
      exact mem_sup.mpr ⟨b, hb, mem_erase.mpr ⟨hab.symm, ha⟩⟩
    have hinf {I : Finset Ω} (hI : I ∈ A.powerset.erase ∅) :
        I.inf (fun a => A.erase a) = A \ I := by
      obtain ⟨hI₀, hIA⟩ := mem_erase.mp hI
      obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hI₀
      ext x
      simp only [mem_inf_iff, mem_erase, mem_sdiff]
      exact ⟨fun h => ⟨(h i hi).2, fun hx => (h x hx).1 rfl⟩,
        fun h a ha => ⟨fun hxa => h.2 (hxa ▸ ha), h.1⟩⟩
    have h := hf.totallyMonotone.sum_le hA fun a => A.erase a
    rw [hsup, sum_congr rfl fun I hI => by rw [hinf hI]] at h
    have h₂ : moebius f A = ∑ I ∈ A.powerset, (-1) ^ #I * f (A \ I) := by
      refine sum_nbij' (A \ ·) (A \ ·) ?_ ?_ ?_ ?_ ?_ <;> simp +contextual
    rw [h₂, ← sum_erase_add _ _ (empty_mem_powerset A)]
    simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib] at h
    simp only [card_empty, pow_zero, one_mul, sdiff_empty]
    linarith

/-- **Characterisation of belief functions** (Shafer): a set function comes from a mass function
if and only if it is nonnegative and totally monotone, and takes the values 0 on the empty set and
1 on the whole frame. -/
theorem isBelief_iff {f : Finset Ω → K} : IsBelief f ↔ ∃ m, IsMass m ∧ bel m = f := by
  constructor
  · intro hf
    refine ⟨moebius f, ⟨hf.moebius_nonneg, ?_, ?_⟩, bel_moebius f⟩
    · simp [moebius, hf.empty]
    · rw [← bel_univ, bel_moebius, hf.univ]
  · rintro ⟨m, hm, rfl⟩
    exact hm.isBelief

/-- In terms of the Möbius transform: `f` is a belief function iff `moebius f` is a mass
function. -/
theorem isBelief_iff_isMass_moebius {f : Finset Ω → K} : IsBelief f ↔ IsMass (moebius f) := by
  rw [isBelief_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rwa [moebius_bel]
  · exact fun h => ⟨_, h, bel_moebius f⟩

/-- Belief is supermodular. This is total monotonicity for two sets. -/
theorem IsMass.bel_add_bel_le {m : Finset Ω → K} (hm : IsMass m) (A B : Finset Ω) :
    bel m A + bel m B ≤ bel m (A ∪ B) + bel m (A ∩ B) := by
  simp only [bel_eq_sum_ite, ← sum_add_distrib]
  refine sum_le_sum fun C _ => ?_
  have h₀ := hm.nonneg C
  simp only [Pi.zero_apply] at h₀
  by_cases hA : C ⊆ A <;> by_cases hB : C ⊆ B
  · simp [hA, hB, subset_inter, hA.trans subset_union_left]
  · simp [hA, hB, subset_inter_iff, hA.trans subset_union_left]
  · simp [hA, hB, subset_inter_iff, hB.trans subset_union_right]
  · simp only [hA, hB, ite_false, subset_inter_iff, and_self, add_zero]
    split
    exacts [h₀, le_rfl]

end BeliefFunctions
