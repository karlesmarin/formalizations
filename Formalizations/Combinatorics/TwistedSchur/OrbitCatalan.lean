/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Int.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# How many dominant vertices: Catalan and 2^(s-1) bounds for the optimal sets of an assignment problem

For 2r pairs of integers with distinct sums, at most the r-th Catalan number of subsets are optimal
for some strictly decreasing positive weights in the assignment of pairs to rows plus and minus: an
optimal bijection forces a ballot condition, and the ballot sets inject into the Dyck words of
semilength r. For the adjacent pairs of the residue classes modulo t of a finite set of integers,
the number of optimal subsets is at most 2^(s-1), where s is the number of classes with at least two
elements, and if Catalan r subsets are optimal with r at least 2 then the number of classes is at
least 2r-2. The step from the Newton polygon of the specialized polynomial to the assignment problem
is not formalized here.

## Main results

* `TwistedSchur.card_exposed_le_catalan`: at most Catalan r subsets are optimal for some strictly decreasing positive weights
* `TwistedSchur.card_uniquelyExposed_le_catalan`: the same for the subsets that are the unique optimum
* `TwistedSchur.card_exposed_le_two_pow_classes`: for adjacent pairs of residue classes, at most 2^(s-1) optimal subsets
* `TwistedSchur.two_mul_sub_two_le_t`: if Catalan r subsets are optimal and r is at least 2, then 2r-2 is at most t

## References

* C. Marín, *Schur polynomials twisted by roots of unity and reciprocal pairs: torsion filters,
  fusion quotients, and total unimodularity at odd order*, arXiv:2608.18302 (2026),
  `schur-orbits-catalan-combinatorics`.
-/

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

namespace TwistedSchur

/-! ### Core: ballot subsets of `{0,…,2r-1}` inject into Dyck words -/

/-- The Dyck-step word of a set of naturals: `U` at the members, `D` at the others, positions `< n`. -/
def stepWord (S : Finset ℕ) (n : ℕ) : List DyckStep :=
  (List.range n).map fun i => if i ∈ S then DyckStep.U else DyckStep.D

lemma count_U_stepWord (S : Finset ℕ) (n : ℕ) :
    (stepWord S n).count DyckStep.U = (S.filter (· < n)).card := by
  induction n with
  | zero => simp [stepWord]
  | succ n ih =>
    have ih' : ((List.range n).map fun i => if i ∈ S then DyckStep.U else DyckStep.D).count
        DyckStep.U = (S.filter (· < n)).card := ih
    have : S.filter (· < n + 1) = if n ∈ S then insert n (S.filter (· < n)) else S.filter (· < n) := by
      ext x; by_cases hn : n ∈ S <;> simp [hn] <;> grind
    simp only [stepWord, List.range_succ, List.map_append, List.count_append, ih']
    rw [this]
    by_cases hn : n ∈ S
    · simp [hn]
    · simp [hn]

lemma count_D_stepWord (S : Finset ℕ) (n : ℕ) :
    (stepWord S n).count DyckStep.D = n - (S.filter (· < n)).card := by
  have h1 : (stepWord S n).count DyckStep.U + (stepWord S n).count DyckStep.D = n := by
    induction n with
    | zero => simp [stepWord]
    | succ n ih =>
      have ih' : ((List.range n).map fun i => if i ∈ S then DyckStep.U else DyckStep.D).count
          DyckStep.U + ((List.range n).map fun i => if i ∈ S then DyckStep.U else DyckStep.D).count
          DyckStep.D = n := ih
      simp only [stepWord, List.range_succ, List.map_append, List.count_append]
      by_cases hn : n ∈ S <;> simp [hn] <;> omega
  have h2 := count_U_stepWord S n
  omega

lemma take_stepWord (S : Finset ℕ) (n m : ℕ) (hm : m ≤ n) :
    (stepWord S n).take m = stepWord S m := by
  unfold stepWord
  rw [← List.map_take]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2; simp

lemma card_filter_lt_le (S : Finset ℕ) (m : ℕ) : (S.filter (· < m)).card ≤ m := by
  calc (S.filter (· < m)).card ≤ (range m).card :=
        card_le_card (fun x hx => by simpa using (mem_filter.1 hx).2)
    _ = m := card_range m

/-- A ballot set: `r` elements of `{0,…,2r-1}`, and at least half of every initial segment. -/
def IsBallot (r : ℕ) (S : Finset ℕ) : Prop :=
  S.card = r ∧ (∀ x ∈ S, x < 2 * r) ∧ ∀ m, m ≤ 2 * r → m ≤ 2 * (S.filter (· < m)).card

/-- The Dyck word of a ballot set. -/
def ballotDyck (r : ℕ) (S : Finset ℕ) (h : IsBallot r S) : DyckWord where
  toList := stepWord S (2 * r)
  count_U_eq_count_D := by
    rw [count_U_stepWord, count_D_stepWord]
    have : S.filter (· < 2 * r) = S := filter_true_of_mem (fun x hx => h.2.1 x hx)
    rw [this, h.1]; omega
  count_D_le_count_U i := by
    by_cases hi : i ≤ 2 * r
    · rw [take_stepWord _ _ _ hi, count_U_stepWord, count_D_stepWord]
      have := h.2.2 i hi
      omega
    · rw [List.take_of_length_le (by simp [stepWord]; omega)]
      rw [count_U_stepWord, count_D_stepWord]
      have : S.filter (· < 2 * r) = S := filter_true_of_mem (fun x hx => h.2.1 x hx)
      rw [this, h.1]; omega

lemma semilength_ballotDyck (r : ℕ) (S : Finset ℕ) (h : IsBallot r S) :
    (ballotDyck r S h).semilength = r := by
  unfold DyckWord.semilength
  show (stepWord S (2 * r)).count DyckStep.U = r
  rw [count_U_stepWord]
  have : S.filter (· < 2 * r) = S := filter_true_of_mem (fun x hx => h.2.1 x hx)
  rw [this, h.1]

lemma mem_of_stepWord_eq {S S' : Finset ℕ} {n : ℕ} (h : stepWord S n = stepWord S' n) {x : ℕ}
    (hx : x < n) : x ∈ S ↔ x ∈ S' := by
  have := congrArg (fun l => l[x]?) h
  simp only [stepWord, List.getElem?_map, List.getElem?_range hx] at this
  simp only [Option.map_some, Option.some.injEq] at this
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ S' <;> simp_all

/-- The ballot sets are at most `catalan r` (in fact exactly). -/
theorem ncard_ballot_le (r : ℕ) : {S : Finset ℕ | IsBallot r S}.ncard ≤ catalan r := by
  classical
  let F : {S : Finset ℕ // IsBallot r S} → {p : DyckWord // p.semilength = r} :=
    fun S => ⟨ballotDyck r S.1 S.2, semilength_ballotDyck r S.1 S.2⟩
  have hF : Function.Injective F := by
    intro S S' h
    have h1 : stepWord S.1 (2 * r) = stepWord S'.1 (2 * r) := by
      have := congrArg (fun p : {p : DyckWord // p.semilength = r} => p.1.toList) h
      exact this
    apply Subtype.ext
    ext x
    by_cases hx : x < 2 * r
    · exact mem_of_stepWord_eq h1 hx
    · constructor <;> intro hh
      · exact absurd (S.2.2.1 x hh) hx
      · exact absurd (S'.2.2.1 x hh) hx
  have hfin : Finite {S : Finset ℕ // IsBallot r S} :=
    Finite.of_injective F hF
  rw [← Nat.card_coe_set_eq]
  calc Nat.card ↥{S : Finset ℕ | IsBallot r S} = Nat.card {S : Finset ℕ // IsBallot r S} := rfl
    _ ≤ Nat.card {p : DyckWord // p.semilength = r} := Nat.card_le_card_of_injective F hF
    _ = catalan r := by
        rw [Nat.card_eq_fintype_card, DyckWord.card_dyckWord_semilength_eq_catalan]


/-! ### The assignment problem on `2 r` pairs -/

section Assignment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value of a bijection `e` of the rows `(+k), (−k)` with the `2 r` pairs: `∑ w k (H (e +k) − L (e −k))`. -/
def assignValue {r : ℕ} (H L : ι → ℤ) (w : Fin r → ℝ) (e : Fin r ⊕ Fin r ≃ ι) : ℝ :=
  ∑ k, w k * ((H (e (Sum.inl k)) : ℝ) - (L (e (Sum.inr k)) : ℝ))

/-- `e` is optimal for the weights `w`. -/
def IsOptimalAssign {r : ℕ} (H L : ι → ℤ) (w : Fin r → ℝ) (e : Fin r ⊕ Fin r ≃ ι) : Prop :=
  ∀ e' : Fin r ⊕ Fin r ≃ ι, assignValue H L w e' ≤ assignValue H L w e

/-- The set `P(e)` of the pairs placed in the rows `+k`. -/
def posSet {r : ℕ} (e : Fin r ⊕ Fin r ≃ ι) : Finset ι := univ.image fun k => e (Sum.inl k)

/-- `P` is optimal for some strictly decreasing positive weights. -/
def IsExposed (r : ℕ) (H L : ι → ℤ) (P : Finset ι) : Prop :=
  ∃ w : Fin r → ℝ, StrictAnti w ∧ (∀ k, 0 < w k) ∧
    ∃ e : Fin r ⊕ Fin r ≃ ι, IsOptimalAssign H L w e ∧ posSet e = P

/-- `P` is the only optimal set for some strictly decreasing positive weights. -/
def IsUniquelyExposed (r : ℕ) (H L : ι → ℤ) (P : Finset ι) : Prop :=
  ∃ w : Fin r → ℝ, StrictAnti w ∧ (∀ k, 0 < w k) ∧
    ∃ e : Fin r ⊕ Fin r ≃ ι, IsOptimalAssign H L w e ∧ posSet e = P ∧
      ∀ e' : Fin r ⊕ Fin r ≃ ι, IsOptimalAssign H L w e' → posSet e' = P

lemma IsUniquelyExposed.isExposed {r : ℕ} {H L : ι → ℤ} {P : Finset ι}
    (h : IsUniquelyExposed r H L P) : IsExposed r H L P := by
  obtain ⟨w, h1, h2, e, h3, h4, -⟩ := h
  exact ⟨w, h1, h2, e, h3, h4⟩

lemma assignValue_swap {r : ℕ} (H L : ι → ℤ) (w : Fin r → ℝ) (e : Fin r ⊕ Fin r ≃ ι) (k : Fin r) :
    assignValue H L w ((Equiv.swap (Sum.inl k) (Sum.inr k)).trans e) =
      assignValue H L w e + w k * ((((H (e (Sum.inr k)) + L (e (Sum.inr k)) : ℤ)) : ℝ) -
        (((H (e (Sum.inl k)) + L (e (Sum.inl k)) : ℤ)) : ℝ)) := by
  unfold assignValue
  have key : ∀ k' : Fin r,
      w k' * ((H (((Equiv.swap (Sum.inl k) (Sum.inr k)).trans e) (Sum.inl k')) : ℝ) -
        (L (((Equiv.swap (Sum.inl k) (Sum.inr k)).trans e) (Sum.inr k')) : ℝ)) =
      w k' * ((H (e (Sum.inl k')) : ℝ) - (L (e (Sum.inr k')) : ℝ)) +
        if k' = k then w k * ((((H (e (Sum.inr k)) + L (e (Sum.inr k)) : ℤ)) : ℝ) -
          (((H (e (Sum.inl k)) + L (e (Sum.inl k)) : ℤ)) : ℝ)) else 0 := by
    intro k'
    by_cases h : k' = k
    · subst h
      simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, ite_true]
      push_cast; ring
    · have h1 : (Sum.inl k' : Fin r ⊕ Fin r) ≠ Sum.inl k := by simpa using h
      have h2 : (Sum.inl k' : Fin r ⊕ Fin r) ≠ Sum.inr k := Sum.inl_ne_inr
      have h3 : (Sum.inr k' : Fin r ⊕ Fin r) ≠ Sum.inl k := Sum.inr_ne_inl
      have h4 : (Sum.inr k' : Fin r ⊕ Fin r) ≠ Sum.inr k := by simpa using h
      simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne h3 h4, h, ite_false, add_zero]
  rw [Finset.sum_congr rfl (fun k' _ => key k'), Finset.sum_add_distrib]
  simp

/-- An optimal bijection puts in the row `+k` a pair with a strictly larger sum than in the row `−k`. -/
lemma C_lt_of_optimal {r : ℕ} (H L : ι → ℤ) (hC : Function.Injective fun i => H i + L i)
    {w : Fin r → ℝ} (hw : ∀ k, 0 < w k) {e : Fin r ⊕ Fin r ≃ ι} (he : IsOptimalAssign H L w e)
    (k : Fin r) :
    H (e (Sum.inr k)) + L (e (Sum.inr k)) < H (e (Sum.inl k)) + L (e (Sum.inl k)) := by
  have h := he ((Equiv.swap (Sum.inl k) (Sum.inr k)).trans e)
  rw [assignValue_swap] at h
  have h1 : w k * ((((H (e (Sum.inr k)) + L (e (Sum.inr k)) : ℤ)) : ℝ) -
        (((H (e (Sum.inl k)) + L (e (Sum.inl k)) : ℤ)) : ℝ)) ≤ 0 := by linarith
  have h2 : (((H (e (Sum.inr k)) + L (e (Sum.inr k)) : ℤ)) : ℝ) -
        (((H (e (Sum.inl k)) + L (e (Sum.inl k)) : ℤ)) : ℝ) ≤ 0 := by
    by_contra hh
    have := mul_pos (hw k) (not_le.1 hh)
    linarith
  have h3 : H (e (Sum.inr k)) + L (e (Sum.inr k)) ≤ H (e (Sum.inl k)) + L (e (Sum.inl k)) := by
    have : (((H (e (Sum.inr k)) + L (e (Sum.inr k)) : ℤ)) : ℝ) ≤
        (((H (e (Sum.inl k)) + L (e (Sum.inl k)) : ℤ)) : ℝ) := by linarith
    exact_mod_cast this
  refine lt_of_le_of_ne h3 ?_
  intro heq
  have := e.injective (hC heq)
  exact Sum.inr_ne_inl this

/-! ranks by decreasing sum -/

/-- The position of `i` when the pairs are listed by decreasing `C`. -/
def crank (C : ι → ℤ) (i : ι) : ℕ := (univ.filter fun j => C i < C j).card

lemma crank_lt_of_lt {C : ι → ℤ} {a b : ι} (h : C a < C b) : crank C b < crank C a := by
  unfold crank
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨b, by simp [h], by simp⟩
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact lt_trans h hx

lemma crank_injective {C : ι → ℤ} (hC : Function.Injective C) : Function.Injective (crank C) := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hC h)) with h | h
  · have := crank_lt_of_lt h; omega
  · have := crank_lt_of_lt h; omega

lemma crank_lt_card (C : ι → ℤ) (i : ι) : crank C i < Fintype.card ι := by
  unfold crank
  have : (univ.filter fun j => C i < C j) ⊂ (univ : Finset ι) :=
    Finset.filter_ssubset.2 ⟨i, mem_univ _, by simp⟩
  simpa using card_lt_card this

lemma crank_surj {C : ι → ℤ} (hC : Function.Injective C) {n : ℕ} (hn : Fintype.card ι = n) :
    ∀ x < n, ∃ i, crank C i = x := by
  have hsub : (univ.image (crank C)) ⊆ range n := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    simpa [hn] using crank_lt_card C i
  have hcd : (univ.image (crank C)).card = n := by
    rw [card_image_of_injective _ (crank_injective hC)]; simpa using hn
  have heq := eq_of_subset_of_card_le hsub (by simp [hcd])
  intro x hx
  have : x ∈ univ.image (crank C) := by rw [heq]; simpa using hx
  obtain ⟨i, -, rfl⟩ := mem_image.1 this
  exact ⟨i, rfl⟩

lemma card_crank_lt {C : ι → ℤ} (hC : Function.Injective C) {n : ℕ} (hn : Fintype.card ι = n)
    {m : ℕ} (hm : m ≤ n) : (univ.filter fun i => crank C i < m).card = m := by
  have : (univ.filter fun i => crank C i < m).image (crank C) = range m := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, hi⟩ := crank_surj hC hn x (lt_of_lt_of_le hx hm)
      exact ⟨i, by rw [hi]; exact hx, hi⟩
  rw [← card_image_of_injective _ (crank_injective hC), this]; simp

lemma exists_inr_of_not_mem {r : ℕ} {e : Fin r ⊕ Fin r ≃ ι} {j : ι} (hj : j ∉ posSet e) :
    ∃ k, j = e (Sum.inr k) := by
  rcases h : e.symm j with k | k
  · exfalso; apply hj
    simp only [posSet, mem_image, mem_univ, true_and]
    exact ⟨k, by rw [← h]; simp⟩
  · exact ⟨k, by rw [← h]; simp⟩

lemma card_posSet {r : ℕ} (e : Fin r ⊕ Fin r ≃ ι) : (posSet e).card = r := by
  unfold posSet
  have hinj : Function.Injective (fun k : Fin r => e (Sum.inl k)) :=
    fun a b h => Sum.inl_injective (e.injective h)
  rw [card_image_of_injective _ hinj]; simp

lemma ballot_of_optimal {r : ℕ} (hcard : Fintype.card ι = 2 * r) (H L : ι → ℤ)
    (hC : Function.Injective fun i => H i + L i) {w : Fin r → ℝ} (hw : ∀ k, 0 < w k)
    {e : Fin r ⊕ Fin r ≃ ι} (he : IsOptimalAssign H L w e) :
    IsBallot r ((posSet e).image (crank fun i => H i + L i)) := by
  set C : ι → ℤ := fun i => H i + L i with hCdef
  have hrk := crank_injective hC
  refine ⟨?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hrk, card_posSet]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    simpa [hcard] using crank_lt_card C i
  · intro m hm
    set P := posSet e with hP
    have hT := card_crank_lt hC hcard hm
    have hsplit := Finset.card_filter_add_card_filter_not (s := univ.filter fun i => crank C i < m)
      (fun i => i ∈ P)
    have hin : ((univ.filter fun i => crank C i < m).filter fun i => i ∈ P) =
        P.filter fun i => crank C i < m := by
      ext i; simp [and_comm]
    have himg : ((P.image (crank C)).filter (· < m)).card = (P.filter fun i => crank C i < m).card := by
      have : (P.image (crank C)).filter (· < m) = (P.filter fun i => crank C i < m).image (crank C) := by
        ext x; simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, h⟩; exact ⟨i, ⟨hi, h⟩, rfl⟩
        · rintro ⟨i, ⟨hi, h⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, h⟩
      rw [this, card_image_of_injective _ hrk]
    have hout : (((univ.filter fun i => crank C i < m).filter fun i => i ∉ P)).card ≤
        ((univ.filter fun i => crank C i < m).filter fun i => i ∈ P).card := by
      refine Finset.card_le_card_of_injOn
        (fun j => e (Sum.inl (Sum.elim id id (e.symm j)))) ?_ ?_
      · intro j hj
        simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
        obtain ⟨k, rfl⟩ := exists_inr_of_not_mem hj.2
        simp only [Equiv.symm_apply_apply, Sum.elim_inr, id]
        refine ⟨?_, ?_⟩
        · exact lt_trans (crank_lt_of_lt (C_lt_of_optimal H L hC hw he k)) hj.1
        · simp [hP, posSet]
      · intro j hj j' hj' hjj
        simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
        obtain ⟨k, rfl⟩ := exists_inr_of_not_mem hj.2
        obtain ⟨k', rfl⟩ := exists_inr_of_not_mem hj'.2
        simp only [Equiv.symm_apply_apply, Sum.elim_inr, id] at hjj
        have := Sum.inl_injective (e.injective hjj)
        rw [this]
    rw [himg]
    rw [hin] at hsplit hout
    omega

end Assignment

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem A.** For `2 r` pairs with pairwise distinct sums `H i + L i`, at most `catalan r` sets `P`
are optimal for some strictly decreasing positive weights. (The bound does not need `L i < H i`.) -/
theorem card_exposed_le_catalan (r : ℕ) (H L : ι → ℤ) (hC : Function.Injective fun i => H i + L i) :
    {P : Finset ι | IsExposed r H L P}.ncard ≤ catalan r := by
  by_cases hne : ∃ P, IsExposed r H L P
  · obtain ⟨P0, w, -, hw, e0, -, -⟩ := hne
    have hcard : Fintype.card ι = 2 * r := by
      have := Fintype.card_congr e0
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    have hfin : {S : Finset ℕ | IsBallot r S}.Finite := by
      refine (Finset.finite_toSet (Finset.powerset (range (2 * r)))).subset ?_
      intro S hS
      simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Set.mem_ofPred_eq] at hS ⊢
      intro x hx
      simpa using hS.2.1 x hx
    refine le_trans (Set.ncard_le_ncard_of_injOn (fun P => P.image (crank fun i => H i + L i)) ?_ ?_ hfin)
      (ncard_ballot_le r)
    · intro P hP
      obtain ⟨w, -, hw, e, he, rfl⟩ := hP
      exact ballot_of_optimal hcard H L hC hw he
    · intro P _ P' _ h
      exact Finset.image_injective (crank_injective hC) h
  · have : {P : Finset ι | IsExposed r H L P} = ∅ := by
      ext P; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hne ⟨P, h⟩
    rw [this]; simp

/-- The paper's version: sets that are the unique optimum at some weights. -/
theorem card_uniquelyExposed_le_catalan (r : ℕ) (H L : ι → ℤ)
    (hC : Function.Injective fun i => H i + L i) :
    {P : Finset ι | IsUniquelyExposed r H L P}.ncard ≤ catalan r := by
  refine le_trans (Set.ncard_le_ncard ?_ ?_) (card_exposed_le_catalan r H L hC)
  · exact fun P hP => IsUniquelyExposed.isExposed hP
  · exact Set.toFinite _

end Main

/-! ### Theorem B: the bound `2 ^ (s - 1)` -/

section CountB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma assignValue_swap_gen {r : ℕ} (H L : ι → ℤ) (w : Fin r → ℝ) (e : Fin r ⊕ Fin r ≃ ι)
    (k k' : Fin r) :
    assignValue H L w ((Equiv.swap (Sum.inl k) (Sum.inr k')).trans e) =
      assignValue H L w e + w k * ((H (e (Sum.inr k')) : ℝ) - H (e (Sum.inl k))) +
        w k' * ((L (e (Sum.inr k')) : ℝ) - L (e (Sum.inl k))) := by
  have hsplit : ∀ e'' : Fin r ⊕ Fin r ≃ ι, assignValue H L w e'' =
      ∑ k'', w k'' * (H (e'' (Sum.inl k'')) : ℝ) - ∑ k'', w k'' * (L (e'' (Sum.inr k'')) : ℝ) := by
    intro e''
    unfold assignValue
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hA : ∑ k'', w k'' * (H (((Equiv.swap (Sum.inl k) (Sum.inr k')).trans e) (Sum.inl k'')) : ℝ) =
      ∑ k'', w k'' * (H (e (Sum.inl k'')) : ℝ) +
        w k * ((H (e (Sum.inr k')) : ℝ) - H (e (Sum.inl k))) := by
    have key : ∀ k'' : Fin r,
        w k'' * (H (((Equiv.swap (Sum.inl k) (Sum.inr k')).trans e) (Sum.inl k'')) : ℝ) =
        w k'' * (H (e (Sum.inl k'')) : ℝ) +
          if k'' = k then w k * ((H (e (Sum.inr k')) : ℝ) - H (e (Sum.inl k))) else 0 := by
      intro k''
      by_cases h : k'' = k
      · subst h
        simp only [Equiv.trans_apply, Equiv.swap_apply_left, ite_true]; ring
      · have h1 : (Sum.inl k'' : Fin r ⊕ Fin r) ≠ Sum.inl k := by simpa using h
        have h2 : (Sum.inl k'' : Fin r ⊕ Fin r) ≠ Sum.inr k' := Sum.inl_ne_inr
        simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, h, ite_false, add_zero]
    rw [Finset.sum_congr rfl (fun k'' _ => key k''), Finset.sum_add_distrib]
    simp
  have hB : ∑ k'', w k'' * (L (((Equiv.swap (Sum.inl k) (Sum.inr k')).trans e) (Sum.inr k'')) : ℝ) =
      ∑ k'', w k'' * (L (e (Sum.inr k'')) : ℝ) +
        w k' * ((L (e (Sum.inl k)) : ℝ) - L (e (Sum.inr k'))) := by
    have key : ∀ k'' : Fin r,
        w k'' * (L (((Equiv.swap (Sum.inl k) (Sum.inr k')).trans e) (Sum.inr k'')) : ℝ) =
        w k'' * (L (e (Sum.inr k'')) : ℝ) +
          if k'' = k' then w k' * ((L (e (Sum.inl k)) : ℝ) - L (e (Sum.inr k'))) else 0 := by
      intro k''
      by_cases h : k'' = k'
      · subst h
        simp only [Equiv.trans_apply, Equiv.swap_apply_right, ite_true]; ring
      · have h1 : (Sum.inr k'' : Fin r ⊕ Fin r) ≠ Sum.inl k := Sum.inr_ne_inl
        have h2 : (Sum.inr k'' : Fin r ⊕ Fin r) ≠ Sum.inr k' := by simpa using h
        simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, h, ite_false, add_zero]
    rw [Finset.sum_congr rfl (fun k'' _ => key k''), Finset.sum_add_distrib]
    simp
  rw [hsplit, hsplit e, hA, hB]
  ring

/-- Exchanging a pair of the rows `+` with one of the rows `−` cannot improve an optimal bijection;
this forces `L j < H i` for `i ∈ P`, `j ∉ P`. -/
lemma L_lt_H_of_optimal {r : ℕ} (H L : ι → ℤ) (hHL : ∀ i, L i < H i) {w : Fin r → ℝ}
    (hw : ∀ k, 0 < w k) {e : Fin r ⊕ Fin r ≃ ι} (he : IsOptimalAssign H L w e) (k k' : Fin r) :
    L (e (Sum.inr k')) < H (e (Sum.inl k)) := by
  by_contra hle
  push Not at hle
  have h := he ((Equiv.swap (Sum.inl k) (Sum.inr k')).trans e)
  rw [assignValue_swap_gen] at h
  have h1 : H (e (Sum.inl k)) < H (e (Sum.inr k')) := lt_of_le_of_lt hle (hHL _)
  have h2 : L (e (Sum.inl k)) < L (e (Sum.inr k')) := lt_of_lt_of_le (hHL _) hle
  have h1' : (H (e (Sum.inl k)) : ℝ) < H (e (Sum.inr k')) := by exact_mod_cast h1
  have h2' : (L (e (Sum.inl k)) : ℝ) < L (e (Sum.inr k')) := by exact_mod_cast h2
  have := mul_pos (hw k) (sub_pos.2 h1')
  have := mul_pos (hw k') (sub_pos.2 h2')
  linarith

lemma L_lt_H_of_mem {r : ℕ} (H L : ι → ℤ) (hHL : ∀ i, L i < H i) {w : Fin r → ℝ}
    (hw : ∀ k, 0 < w k) {e : Fin r ⊕ Fin r ≃ ι} (he : IsOptimalAssign H L w e) {i j : ι}
    (hi : i ∈ posSet e) (hj : j ∉ posSet e) : L j < H i := by
  simp only [posSet, mem_image, mem_univ, true_and] at hi
  obtain ⟨k, rfl⟩ := hi
  obtain ⟨k', rfl⟩ := exists_inr_of_not_mem hj
  exact L_lt_H_of_optimal H L hHL hw he k k'

/-- The pairs whose lower element is `> b`. -/
def upperSet (L : ι → ℤ) (b : ℤ) : Finset ι := univ.filter fun p => b < L p

/-- The pairs with `L ≤ b < H`: the pairs that straddle `b`. -/
def straddleSet (H L : ι → ℤ) (b : ℤ) : Finset ι := univ.filter fun p => L p ≤ b ∧ b < H p

omit [DecidableEq ι] in
lemma mem_upperSet {L : ι → ℤ} {b : ℤ} {p : ι} : p ∈ upperSet L b ↔ b < L p := by
  simp [upperSet]

omit [DecidableEq ι] in
lemma mem_straddleSet {H L : ι → ℤ} {b : ℤ} {p : ι} :
    p ∈ straddleSet H L b ↔ L p ≤ b ∧ b < H p := by
  simp [straddleSet]

lemma card_upperSet_lt {L : ι → ℤ} {b b' : ℤ} (h : b' < b) {j : ι} (hj : L j = b) :
    (upperSet L b).card < (upperSet L b').card := by
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, mem_upperSet.2 (by omega), fun hh => by have := mem_upperSet.1 hh; omega⟩
  · intro p hp
    exact mem_upperSet.2 (lt_trans h (mem_upperSet.1 hp))

lemma exposed_struct {r : ℕ} (hr : 1 ≤ r) (H L : ι → ℤ) (hHL : ∀ i, L i < H i) {P : Finset ι}
    (hP : IsExposed r H L P) :
    ∃ j, j ∉ P ∧ (∀ j', j' ∉ P → L j' ≤ L j) ∧ (∀ i ∈ P, L j < H i) ∧ P.card = r := by
  obtain ⟨w, -, hw, e, he, rfl⟩ := hP
  have hcard : Fintype.card ι = 2 * r := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have hc : (posSet e)ᶜ.card = r := by
    rw [Finset.card_compl, card_posSet, hcard]; omega
  have hne : (posSet e)ᶜ.Nonempty := by
    rw [← Finset.card_pos, hc]; omega
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ L hne
  refine ⟨j, by simpa using hj, fun j' hj' => hmax j' (by simpa using hj'), fun i hi => ?_,
    card_posSet e⟩
  exact L_lt_H_of_mem H L hHL hw he hi (by simpa using hj)

lemma exposed_decomp {H L : ι → ℤ} {P : Finset ι} {j : ι} (_hj : j ∉ P)
    (hmax : ∀ j', j' ∉ P → L j' ≤ L j) (hlt : ∀ i ∈ P, L j < H i) :
    P = upperSet L (L j) ∪ P ∩ straddleSet H L (L j) ∧
      Disjoint (upperSet L (L j)) (P ∩ straddleSet H L (L j)) := by
  constructor
  · ext p
    simp only [mem_union, mem_inter, mem_upperSet, mem_straddleSet]
    constructor
    · intro hp
      by_cases h : L j < L p
      · exact Or.inl h
      · exact Or.inr ⟨hp, by omega, hlt p hp⟩
    · rintro (h | ⟨h, -⟩)
      · by_contra hp
        have := hmax p hp
        omega
      · exact h
  · rw [Finset.disjoint_left]
    intro p hp hq
    rw [mem_upperSet] at hp
    rw [mem_inter, mem_straddleSet] at hq
    omega

/-- **Theorem B (abstract form).** Let the `2 r` pairs carry a class `cl` such that the pairs that
straddle any `b` lie in different classes, and the classes number at most `s`. If `L` is injective and
`r ≥ 1`, at most `2 ^ (s - 1)` sets are optimal for some strictly decreasing positive weights. -/
theorem card_exposed_le_two_pow (r : ℕ) (hr : 1 ≤ r) (H L : ι → ℤ) (hHL : ∀ i, L i < H i)
    (hL : Function.Injective L) {κ : Type*} [DecidableEq κ] (cl : ι → κ) (s : ℕ)
    (hs : (univ.image cl).card ≤ s)
    (hstr : ∀ (b : ℤ) (p q : ι), L p ≤ b → b < H p → L q ≤ b → b < H q → cl p = cl q → p = q) :
    {P : Finset ι | IsExposed r H L P}.ncard ≤ 2 ^ (s - 1) := by
  classical
  set E : Finset (Finset ι) := univ.filter fun P => IsExposed r H L P with hE
  have hEset : {P : Finset ι | IsExposed r H L P} = ↑E := by
    ext P; simp [hE]
  rw [hEset, Set.ncard_coe_finset]
  have hStr : ∀ b, (straddleSet H L b).card ≤ s := by
    intro b
    refine le_trans ?_ hs
    refine Finset.card_le_card_of_injOn cl (fun p _ => mem_image_of_mem _ (mem_univ _)) ?_
    intro p hp q hq h
    rw [Finset.mem_coe, mem_straddleSet] at hp hq
    exact hstr b p q hp.1 hp.2 hq.1 hq.2 h
  by_cases hEne : E.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hEne]; simp
  have hstruct : ∀ P ∈ E, ∃ j, j ∉ P ∧ (∀ j', j' ∉ P → L j' ≤ L j) ∧ (∀ i ∈ P, L j < H i) ∧
      P.card = r := fun P hP => exposed_struct hr H L hHL (by simpa [hE] using hP)
  have : Nonempty ι := by
    obtain ⟨P, hP⟩ := hEne
    obtain ⟨j, -⟩ := hstruct P hP
    exact ⟨j⟩
  choose! jf hjf using hstruct
  have hjmem : ∀ P ∈ E, jf P ∈ straddleSet H L (L (jf P)) := fun P hP =>
    mem_straddleSet.2 ⟨le_rfl, hHL _⟩
  have hdec : ∀ P ∈ E, P = upperSet L (L (jf P)) ∪ P ∩ straddleSet H L (L (jf P)) ∧
      Disjoint (upperSet L (L (jf P))) (P ∩ straddleSet H L (L (jf P))) := fun P hP =>
    exposed_decomp (hjf P hP).1 (hjf P hP).2.1 (hjf P hP).2.2.1
  have hcardY : ∀ P ∈ E, (upperSet L (L (jf P))).card + (P ∩ straddleSet H L (L (jf P))).card = P.card := by
    intro P hP
    conv_rhs => rw [(hdec P hP).1]
    exact (Finset.card_union_eq_card_add_card.2 (hdec P hP).2).symm
  have hb_eq : ∀ P ∈ E, ∀ P' ∈ E, (P ∩ straddleSet H L (L (jf P))).card =
      (P' ∩ straddleSet H L (L (jf P'))).card → L (jf P) = L (jf P') := by
    intro P hP P' hP' hy
    have c1 := hcardY P hP
    have c2 := hcardY P' hP'
    rw [(hjf P hP).2.2.2] at c1
    rw [(hjf P' hP').2.2.2] at c2
    rcases lt_trichotomy (L (jf P)) (L (jf P')) with h | h | h
    · have := card_upperSet_lt h (j := jf P') rfl
      omega
    · exact h
    · have := card_upperSet_lt h (j := jf P) rfl
      omega
  have hs1 : 1 ≤ s := by
    obtain ⟨P, hP⟩ := hEne
    have := card_pos.2 ⟨jf P, hjmem P hP⟩
    exact le_trans this (hStr _)
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- the fibres
  let F : ℕ → Finset (Finset ι) := fun y => E.filter fun P => (P ∩ straddleSet H L (L (jf P))).card = y
  have hF : ∀ y, (F y).card ≤ n.choose y := by
    intro y
    by_cases hFn : (F y).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.1 hFn]; simp
    obtain ⟨P0, hP0⟩ := hFn
    simp only [F, mem_filter] at hP0
    set b0 := L (jf P0) with hb0
    have hmaps : ∀ P ∈ F y, P ∩ straddleSet H L b0 ∈
        powersetCard y ((straddleSet H L b0).erase (jf P0)) := by
      intro P hP
      simp only [F, mem_filter] at hP
      have hbb : L (jf P) = b0 := hb_eq P hP.1 P0 hP0.1 (by rw [hP.2, hP0.2])
      have hj : jf P = jf P0 := hL hbb
      rw [mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [mem_inter] at hx
        rw [mem_erase]
        refine ⟨?_, hx.2⟩
        rintro rfl
        rw [← hj] at hx
        exact (hjf P hP.1).1 hx.1
      · rw [← hbb]; exact hP.2
    have hinj : Set.InjOn (fun P => P ∩ straddleSet H L b0) ↑(F y) := by
      intro P hP P' hP' h
      simp only [Finset.mem_coe, F, mem_filter] at hP hP'
      have h1 : L (jf P) = b0 := hb_eq P hP.1 P0 hP0.1 (by rw [hP.2, hP0.2])
      have h2 : L (jf P') = b0 := hb_eq P' hP'.1 P0 hP0.1 (by rw [hP'.2, hP0.2])
      have e1 := (hdec P hP.1).1
      have e2 := (hdec P' hP'.1).1
      rw [h1] at e1
      rw [h2] at e2
      simp only at h
      rw [e1, e2, h]
    have hc := Finset.card_le_card_of_injOn _ (fun P hP => hmaps P hP) hinj
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (hjmem P0 hP0.1)] at hc
    refine le_trans hc (Nat.choose_le_choose y ?_)
    have h1 := hStr (L (jf P0))
    have h2 := hStr b0
    omega
  have hcover : E ⊆ (range (n + 1)).biUnion F := by
    intro P hP
    rw [mem_biUnion]
    refine ⟨(P ∩ straddleSet H L (L (jf P))).card, ?_, ?_⟩
    · rw [mem_range]
      have hsub : P ∩ straddleSet H L (L (jf P)) ⊆ (straddleSet H L (L (jf P))).erase (jf P) := by
        intro x hx
        rw [mem_inter] at hx
        rw [mem_erase]
        refine ⟨?_, hx.2⟩
        rintro rfl
        exact (hjf P hP).1 hx.1
      have := card_le_card hsub
      rw [Finset.card_erase_of_mem (hjmem P hP)] at this
      have := hStr (L (jf P))
      omega
    · simp [F, hP]
  calc E.card ≤ ((range (n + 1)).biUnion F).card := card_le_card hcover
    _ ≤ ∑ y ∈ range (n + 1), (F y).card := Finset.card_biUnion_le
    _ ≤ ∑ y ∈ range (n + 1), n.choose y := Finset.sum_le_sum fun y _ => hF y
    _ = 2 ^ n := Nat.sum_range_choose n

end CountB

/-! ### Theorem B for the adjacent pairs of the residue classes of a finite set of integers -/

section Classes

/-- The adjacent pairs `(H, L)` of the residue classes modulo `t` of `β`: `L < H` in `β`, `t ∣ H - L`,
and no element of `β` of the same class lies strictly between. -/
def adjPairs (t : ℕ) (β : Finset ℤ) : Finset (ℤ × ℤ) :=
  (β ×ˢ β).filter fun p =>
    p.2 < p.1 ∧ (t : ℤ) ∣ p.1 - p.2 ∧ ∀ x ∈ β, (t : ℤ) ∣ p.1 - x → ¬ (p.2 < x ∧ x < p.1)

/-- The residue classes modulo `t` that `β` meets in at least two elements. -/
def multiClasses (t : ℕ) (β : Finset ℤ) : Finset ℤ :=
  (β.image fun x => x % (t : ℤ)).filter fun c => 2 ≤ (β.filter fun x => x % (t : ℤ) = c).card

lemma mem_adjPairs {t : ℕ} {β : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ adjPairs t β ↔ (p.1 ∈ β ∧ p.2 ∈ β) ∧ p.2 < p.1 ∧ (t : ℤ) ∣ p.1 - p.2 ∧
      ∀ x ∈ β, (t : ℤ) ∣ p.1 - x → ¬ (p.2 < x ∧ x < p.1) := by
  simp [adjPairs, Finset.mem_product]

private lemma adj_between {t : ℕ} {β : Finset ℤ} {p q : adjPairs t β} {b : ℤ}
    (hp : p.1.2 ≤ b) (hq : b < q.1.1) (hmod : p.1.1 % (t : ℤ) = q.1.1 % (t : ℤ))
    (hlt : q.1.1 < p.1.1) : False := by
  obtain ⟨⟨hp1, hp2⟩, hp3, hp4, hp5⟩ := mem_adjPairs.1 p.2
  obtain ⟨⟨hq1, hq2⟩, hq3, hq4, hq5⟩ := mem_adjPairs.1 q.2
  have hd : (t : ℤ) ∣ p.1.1 - q.1.1 := (Int.modEq_iff_dvd.1 hmod.symm)
  exact hp5 q.1.1 hq1 hd ⟨by omega, hlt⟩

/-- Class bound: pairs that straddle a common `b` and lie in the same class coincide. -/
lemma adj_straddle {t : ℕ} {β : Finset ℤ} (b : ℤ) (p q : adjPairs t β) (hp1 : p.1.2 ≤ b)
    (hp2 : b < p.1.1) (hq1 : q.1.2 ≤ b) (hq2 : b < q.1.1)
    (h : p.1.1 % (t : ℤ) = q.1.1 % (t : ℤ)) : p = q := by
  rcases lt_trichotomy p.1.1 q.1.1 with hlt | heq | hgt
  · exact (adj_between (p := q) (q := p) hq1 hp2 h.symm hlt).elim
  · obtain ⟨⟨hp1', hp2'⟩, hp3, hp4, hp5⟩ := mem_adjPairs.1 p.2
    obtain ⟨⟨hq1', hq2'⟩, hq3, hq4, hq5⟩ := mem_adjPairs.1 q.2
    have e1 : q.1.2 ≤ p.1.2 := by
      by_contra hh
      exact hp5 q.1.2 hq2' (by rw [heq]; exact hq4) ⟨by omega, by omega⟩
    have e2 : p.1.2 ≤ q.1.2 := by
      by_contra hh
      exact hq5 p.1.2 hp2' (by rw [← heq]; exact hp4) ⟨by omega, by omega⟩
    exact Subtype.ext (Prod.ext heq (le_antisymm e2 e1))
  · exact (adj_between (p := p) (q := q) hp1 hq2 h hgt).elim

lemma adj_L_injective (t : ℕ) (β : Finset ℤ) :
    Function.Injective fun p : adjPairs t β => p.1.2 := by
  intro p q h
  have h : p.1.2 = q.1.2 := h
  obtain ⟨⟨hp1', hp2'⟩, hp3, hp4, hp5⟩ := mem_adjPairs.1 p.2
  obtain ⟨⟨hq1', hq2'⟩, hq3, hq4, hq5⟩ := mem_adjPairs.1 q.2
  have hmod : p.1.1 % (t : ℤ) = q.1.1 % (t : ℤ) := by
    have a1 : p.1.2 % (t : ℤ) = p.1.1 % (t : ℤ) := Int.modEq_iff_dvd.2 hp4
    have a2 : q.1.2 % (t : ℤ) = q.1.1 % (t : ℤ) := Int.modEq_iff_dvd.2 hq4
    rw [← a1, ← a2, h]
  have e1 : p.1.1 ≤ q.1.1 := by
    by_contra hh
    exact hp5 q.1.1 hq1' (Int.modEq_iff_dvd.1 hmod.symm) ⟨by omega, by omega⟩
  have e2 : q.1.1 ≤ p.1.1 := by
    by_contra hh
    exact hq5 p.1.1 hp1' (Int.modEq_iff_dvd.1 hmod) ⟨by omega, by omega⟩
  exact Subtype.ext (Prod.ext (le_antisymm e1 e2) h)

lemma adj_class_mem {t : ℕ} {β : Finset ℤ} (p : adjPairs t β) :
    p.1.1 % (t : ℤ) ∈ multiClasses t β := by
  obtain ⟨⟨hp1, hp2⟩, hp3, hp4, hp5⟩ := mem_adjPairs.1 p.2
  unfold multiClasses
  rw [Finset.mem_filter]
  refine ⟨mem_image_of_mem _ hp1, ?_⟩
  have hmod : p.1.2 % (t : ℤ) = p.1.1 % (t : ℤ) := Int.modEq_iff_dvd.2 hp4
  have hsub : ({p.1.2, p.1.1} : Finset ℤ) ⊆ β.filter fun x => x % (t : ℤ) = p.1.1 % (t : ℤ) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl
    · exact ⟨hp2, hmod⟩
    · exact ⟨hp1, rfl⟩
  have := card_le_card hsub
  rw [Finset.card_pair (by omega)] at this
  exact this

/-- **Theorem B.** For the adjacent pairs of the residue classes modulo `t` of a finite set `β` of integers
(no hypothesis on the number of elements or on the occupied classes is needed for the bound), and `r ≥ 1`,
at most `2 ^ (s - 1)` sets `P` are optimal for some strictly decreasing positive weights, where `s` is the number of classes with
at least two elements. -/
theorem card_exposed_le_two_pow_classes (t r : ℕ) (hr : 1 ≤ r) (β : Finset ℤ) :
    {P : Finset (adjPairs t β) |
        IsExposed r (fun p => p.1.1) (fun p => p.1.2) P}.ncard ≤ 2 ^ ((multiClasses t β).card - 1) := by
  refine card_exposed_le_two_pow r hr (fun p : adjPairs t β => p.1.1) (fun p => p.1.2)
    (fun p => by obtain ⟨-, h, -⟩ := mem_adjPairs.1 p.2; exact h) (adj_L_injective t β)
    (fun p : adjPairs t β => p.1.1 % (t : ℤ)) (multiClasses t β).card ?_ ?_
  · refine card_le_card ?_
    intro c hc
    obtain ⟨p, -, rfl⟩ := mem_image.1 hc
    exact adj_class_mem p
  · intro b p q h1 h2 h3 h4 h5
    exact adj_straddle b p q h1 h2 h3 h4 h5

end Classes

section Examples

/-- The hypotheses are not vacuous: the two adjacent pairs `(2,1)`, `(1,0)` of `{0,1,2}` (one class, `t = 1`,
`r = 1`, so `t + 2 r = 3` elements); the set `{0}` is optimal for the weight `1`. -/
example : IsExposed 1 (![2, 1] : Fin (1 + 1) → ℤ) (![1, 0] : Fin (1 + 1) → ℤ) {0} := by
  have h0 : (finSumFinEquiv (Sum.inl (0 : Fin 1)) : Fin (1 + 1)) = 0 := rfl
  have h1 : (finSumFinEquiv (Sum.inr (0 : Fin 1)) : Fin (1 + 1)) = 1 := rfl
  refine ⟨fun _ => 1, ?_, fun _ => one_pos, finSumFinEquiv, ?_, ?_⟩
  · intro a b hab
    have := Subsingleton.elim a b
    subst this
    exact absurd hab (lt_irrefl _)
  · intro e'
    have hne : e' (Sum.inl 0) ≠ e' (Sum.inr 0) := fun h => by simpa using e'.injective h
    simp only [assignValue, Fin.sum_univ_one, h0, h1]
    generalize e' (Sum.inl 0) = a at hne ⊢
    generalize e' (Sum.inr 0) = b at hne ⊢
    fin_cases a <;> fin_cases b <;> simp at hne ⊢
  · ext x
    simp [posSet, h0]

/-- The adjacent pairs of `{0,1,2}` modulo `1`. -/
example : adjPairs 1 {0, 1, 2} = {(2, 1), (1, 0)} := by decide

end Examples

/-! ### Theorem C: if `catalan r` sets are optimal, `2 r - 2 ≤ t` -/

section NecessityC

/-- A ballot set containing `j` and not `i`, for `1 ≤ i < j ≤ 2 r - 2` (the paper's «the element `j` and the first
`r - 1` numbers different from `i` and `j`», in closed form). -/
lemma exists_ballot_mem_not_mem {r i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j + 2 ≤ 2 * r) :
    ∃ S : Finset ℕ, IsBallot r S ∧ j ∈ S ∧ i ∉ S := by
  by_cases h1 : j ≤ r
  · refine ⟨(range (r + 1)).erase i, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (mem_range.2 (by omega)), card_range]; omega
    · intro x hx; rw [mem_erase, mem_range] at hx; omega
    · intro m hm
      have hsub : (range (min m (r + 1))).erase i ⊆ ((range (r + 1)).erase i).filter (· < m) := by
        intro x hx
        rw [mem_erase, mem_range] at hx
        rw [mem_filter, mem_erase, mem_range]
        omega
      have hA : min m (r + 1) - 1 ≤ (((range (r + 1)).erase i).filter (· < m)).card := by
        have := Finset.pred_card_le_card_erase (s := range (min m (r + 1))) (a := i)
        rw [card_range] at this
        exact le_trans this (card_le_card hsub)
      have hB : 1 ≤ m → 1 ≤ (((range (r + 1)).erase i).filter (· < m)).card := by
        intro hm1
        apply Finset.card_pos.2
        exact ⟨0, by rw [mem_filter, mem_erase, mem_range]; omega⟩
      omega
    · rw [mem_erase, mem_range]; omega
    · intro hh; rw [mem_erase] at hh; exact hh.1 rfl
  · by_cases h2 : i < r
    · have hjn : j ∉ (range r).erase i := fun hh => by rw [mem_erase, mem_range] at hh; omega
      refine ⟨insert j ((range r).erase i), ⟨?_, ?_, ?_⟩, mem_insert_self _ _, ?_⟩
      · rw [Finset.card_insert_of_notMem hjn, Finset.card_erase_of_mem (mem_range.2 h2), card_range]
        omega
      · intro x hx; rw [mem_insert, mem_erase, mem_range] at hx; omega
      · intro m hm
        have hsub : (range (min m r)).erase i ⊆ (insert j ((range r).erase i)).filter (· < m) := by
          intro x hx
          rw [mem_erase, mem_range] at hx
          rw [mem_filter, mem_insert, mem_erase, mem_range]
          omega
        have h3 := Finset.pred_card_le_card_erase (s := range (min m r)) (a := i)
        rw [card_range] at h3
        have hA : min m r - 1 ≤ ((insert j ((range r).erase i)).filter (· < m)).card :=
          le_trans h3 (card_le_card hsub)
        have hC : j < m → min m r ≤ ((insert j ((range r).erase i)).filter (· < m)).card := by
          intro hjm
          have hjn' : j ∉ (range (min m r)).erase i := fun hh => by
            rw [mem_erase, mem_range] at hh; omega
          have hsub2 : insert j ((range (min m r)).erase i) ⊆
              (insert j ((range r).erase i)).filter (· < m) := by
            intro x hx
            rw [mem_insert, mem_erase, mem_range] at hx
            rw [mem_filter, mem_insert, mem_erase, mem_range]
            omega
          have := card_le_card hsub2
          rw [Finset.card_insert_of_notMem hjn'] at this
          omega
        have hB : 1 ≤ m → 1 ≤ ((insert j ((range r).erase i)).filter (· < m)).card := by
          intro hm1
          apply Finset.card_pos.2
          exact ⟨0, by rw [mem_filter, mem_insert, mem_erase, mem_range]; omega⟩
        omega
      · intro hh
        rw [mem_insert, mem_erase] at hh
        rcases hh with h | ⟨h, -⟩
        · omega
        · exact h rfl
    · have hjn : j ∉ range (r - 1) := fun hh => by rw [mem_range] at hh; omega
      refine ⟨insert j (range (r - 1)), ⟨?_, ?_, ?_⟩, mem_insert_self _ _, ?_⟩
      · rw [Finset.card_insert_of_notMem hjn, card_range]; omega
      · intro x hx; rw [mem_insert, mem_range] at hx; omega
      · intro m hm
        have hsub : range (min m (r - 1)) ⊆ (insert j (range (r - 1))).filter (· < m) := by
          intro x hx
          rw [mem_range] at hx
          rw [mem_filter, mem_insert, mem_range]
          omega
        have hA : min m (r - 1) ≤ ((insert j (range (r - 1))).filter (· < m)).card := by
          have := card_le_card hsub
          rwa [card_range] at this
        have hC : j < m → min m (r - 1) + 1 ≤ ((insert j (range (r - 1))).filter (· < m)).card := by
          intro hjm
          have hjn' : j ∉ range (min m (r - 1)) := fun hh => by rw [mem_range] at hh; omega
          have hsub2 : insert j (range (min m (r - 1))) ⊆
              (insert j (range (r - 1))).filter (· < m) := by
            intro x hx
            rw [mem_insert, mem_range] at hx
            rw [mem_filter, mem_insert, mem_range]
            omega
          have := card_le_card hsub2
          rwa [Finset.card_insert_of_notMem hjn', card_range] at this
        omega
      · intro hh
        rw [mem_insert, mem_range] at hh
        omega

lemma catalan_pos' (r : ℕ) : 0 < catalan r := by
  have h : ∃ p : DyckWord, p.semilength = r := by
    induction r with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨p.nest, by simp [hp]⟩
  obtain ⟨p, hp⟩ := h
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan]
  exact Fintype.card_pos_iff.2 ⟨⟨p, hp⟩⟩

lemma ballot_finite (r : ℕ) : {S : Finset ℕ | IsBallot r S}.Finite := by
  refine (Finset.finite_toSet (Finset.powerset (range (2 * r)))).subset ?_
  intro S hS
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff]
  intro x hx
  simpa using hS.2.1 x hx

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma card_eq_of_exposed {r : ℕ} {H L : ι → ℤ} {P : Finset ι} (hP : IsExposed r H L P) :
    Fintype.card ι = 2 * r := by
  obtain ⟨w, -, hw, e0, -, -⟩ := hP
  have := Fintype.card_congr e0
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- If `catalan r` sets are optimal, every ballot set is the rank image of an optimal set. -/
lemma exists_exposed_of_ballot (r : ℕ) (H L : ι → ℤ) (hC : Function.Injective fun i => H i + L i)
    (hcat : catalan r ≤ {P : Finset ι | IsExposed r H L P}.ncard) {S : Finset ℕ} (hS : IsBallot r S) :
    ∃ P, IsExposed r H L P ∧ P.image (crank fun i => H i + L i) = S := by
  have hne : ∃ P, IsExposed r H L P := by
    by_contra hh
    have : {P : Finset ι | IsExposed r H L P} = ∅ := by
      ext P; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun h => hh ⟨P, h⟩
    rw [this] at hcat
    simp only [Set.ncard_empty] at hcat
    have := catalan_pos' r
    omega
  obtain ⟨P0, hP0⟩ := hne
  have hcard := card_eq_of_exposed hP0
  have hinj : Set.InjOn (fun P : Finset ι => P.image (crank fun i => H i + L i))
      {P : Finset ι | IsExposed r H L P} := fun P _ P' _ h =>
    Finset.image_injective (crank_injective hC) h
  have hsub : (fun P : Finset ι => P.image (crank fun i => H i + L i)) ''
      {P : Finset ι | IsExposed r H L P} ⊆ {S : Finset ℕ | IsBallot r S} := by
    rintro _ ⟨P, ⟨w, -, hw, e, he, rfl⟩, rfl⟩
    exact ballot_of_optimal hcard H L hC hw he
  have hle : {S : Finset ℕ | IsBallot r S}.ncard ≤
      ((fun P : Finset ι => P.image (crank fun i => H i + L i)) ''
        {P : Finset ι | IsExposed r H L P}).ncard := by
    rw [hinj.ncard_image]
    exact le_trans (ncard_ballot_le r) hcat
  have heq := Set.eq_of_subset_of_ncard_le hsub hle (ballot_finite r)
  have hmem : S ∈ {S : Finset ℕ | IsBallot r S} := hS
  rw [← heq] at hmem
  obtain ⟨P, hP, hPS⟩ := hmem
  exact ⟨P, hP, hPS⟩

/-- **Theorem C (abstract form).** If `catalan r` sets are optimal for some strictly decreasing positive weights, `r ≥ 2`, then
the pairs of ranks `2, …, 2r - 1` (by decreasing sum) lie in pairwise different classes. -/
theorem distinct_class_of_catalan (r : ℕ) (H L : ι → ℤ) (hHL : ∀ i, L i < H i)
    (hC : Function.Injective fun i => H i + L i) {κ : Type*} (cl : ι → κ)
    (hcls : ∀ p q, cl p = cl q → H q + L q < H p + L p → H q ≤ L p)
    (hcat : catalan r ≤ {P : Finset ι | IsExposed r H L P}.ncard) (p q : ι)
    (hp : 1 ≤ crank (fun i => H i + L i) p)
    (hpq : crank (fun i => H i + L i) p < crank (fun i => H i + L i) q)
    (hq : crank (fun i => H i + L i) q + 2 ≤ 2 * r) : cl p ≠ cl q := by
  intro hcl
  obtain ⟨S, hS, hjS, hiS⟩ := exists_ballot_mem_not_mem hp hpq hq
  obtain ⟨P, hP, hPS⟩ := exists_exposed_of_ballot r H L hC hcat hS
  have hrk := crank_injective hC
  have hqP : q ∈ P := by
    rw [← hPS, mem_image] at hjS
    obtain ⟨x, hx, hxq⟩ := hjS
    rwa [hrk hxq] at hx
  have hpP : p ∉ P := fun hh => hiS (by rw [← hPS]; exact mem_image_of_mem _ hh)
  have hlt : H q + L q < H p + L p := by
    by_contra hh
    push Not at hh
    rcases lt_or_eq_of_le hh with h | h
    · have := crank_lt_of_lt (C := fun i => H i + L i) h
      omega
    · have := hC h
      subst this
      omega
  obtain ⟨w, -, hw, e, he, rfl⟩ := hP
  have h1 := L_lt_H_of_mem H L hHL hw he hqP hpP
  have h2 := hcls p q hcl hlt
  omega

end NecessityC

section ClassesC

lemma adj_eq_of_H_eq {t : ℕ} {β : Finset ℤ} (p q : adjPairs t β) (heq : p.1.1 = q.1.1) : p = q := by
  obtain ⟨⟨hp1', hp2'⟩, hp3, hp4, hp5⟩ := mem_adjPairs.1 p.2
  obtain ⟨⟨hq1', hq2'⟩, hq3, hq4, hq5⟩ := mem_adjPairs.1 q.2
  have e1 : q.1.2 ≤ p.1.2 := by
    by_contra hh
    exact hp5 q.1.2 hq2' (by rw [heq]; exact hq4) ⟨by omega, by omega⟩
  have e2 : p.1.2 ≤ q.1.2 := by
    by_contra hh
    exact hq5 p.1.2 hp2' (by rw [← heq]; exact hp4) ⟨by omega, by omega⟩
  exact Subtype.ext (Prod.ext heq (le_antisymm e2 e1))

lemma adj_cls {t : ℕ} {β : Finset ℤ} (p q : adjPairs t β)
    (hcl : p.1.1 % (t : ℤ) = q.1.1 % (t : ℤ)) (hlt : q.1.1 + q.1.2 < p.1.1 + p.1.2) :
    q.1.1 ≤ p.1.2 := by
  obtain ⟨⟨hp1, hp2⟩, hp3, hp4, hp5⟩ := mem_adjPairs.1 p.2
  obtain ⟨⟨hq1, hq2⟩, hq3, hq4, hq5⟩ := mem_adjPairs.1 q.2
  by_contra hh
  push Not at hh
  rcases lt_trichotomy q.1.1 p.1.1 with h | h | h
  · exact hp5 q.1.1 hq1 (Int.modEq_iff_dvd.1 hcl.symm) ⟨hh, h⟩
  · have := adj_eq_of_H_eq p q h.symm
    subst this
    omega
  · by_cases h' : q.1.2 < p.1.1
    · exact hq5 p.1.1 hp1 (Int.modEq_iff_dvd.1 hcl) ⟨h', h⟩
    · omega

/-- **Theorem C.** If the sums of the adjacent pairs of the classes modulo `t > 0` of `β` are pairwise distinct,
`r ≥ 2`, and at least `catalan r` sets are optimal for some strictly decreasing positive weights, then `2 r - 2 ≤ t`. -/
theorem two_mul_sub_two_le_t (t r : ℕ) (ht : 0 < t) (hr : 2 ≤ r) (β : Finset ℤ)
    (hC : Function.Injective fun p : adjPairs t β => p.1.1 + p.1.2)
    (hcat : catalan r ≤
      {P : Finset (adjPairs t β) | IsExposed r (fun p => p.1.1) (fun p => p.1.2) P}.ncard) :
    2 * r - 2 ≤ t := by
  classical
  set C : adjPairs t β → ℤ := fun p => p.1.1 + p.1.2 with hCdef
  have hne : ∃ P, IsExposed r (fun p : adjPairs t β => p.1.1) (fun p => p.1.2) P := by
    by_contra hh
    have : {P : Finset (adjPairs t β) | IsExposed r (fun p : adjPairs t β => p.1.1) (fun p => p.1.2) P} = ∅ := by
      ext P; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun h => hh ⟨P, h⟩
    rw [this] at hcat
    simp only [Set.ncard_empty] at hcat
    have := catalan_pos' r
    omega
  obtain ⟨P0, hP0⟩ := hne
  have hcard := card_eq_of_exposed hP0
  have hrk := crank_injective hC
  set Q : Finset (adjPairs t β) := univ.filter fun p => 1 ≤ crank C p ∧ crank C p + 2 ≤ 2 * r with hQ
  have hcl : Set.InjOn (fun p : adjPairs t β => p.1.1 % (t : ℤ)) ↑Q := by
    intro p hp q hq h
    simp only [Finset.mem_coe, hQ, mem_filter, mem_univ, true_and] at hp hq
    by_contra hne
    have hne' : crank C p ≠ crank C q := fun h' => hne (hrk h')
    rcases lt_or_gt_of_ne hne' with h1 | h1
    · exact distinct_class_of_catalan r (fun p : adjPairs t β => p.1.1) (fun p => p.1.2)
        (fun p => by obtain ⟨-, h, -⟩ := mem_adjPairs.1 p.2; exact h) hC
        (fun p : adjPairs t β => p.1.1 % (t : ℤ)) (fun p q h1 h2 => adj_cls p q h1 h2) hcat p q hp.1 h1 hq.2 h
    · exact distinct_class_of_catalan r (fun p : adjPairs t β => p.1.1) (fun p => p.1.2)
        (fun p => by obtain ⟨-, h, -⟩ := mem_adjPairs.1 p.2; exact h) hC
        (fun p : adjPairs t β => p.1.1 % (t : ℤ)) (fun p q h1 h2 => adj_cls p q h1 h2) hcat q p hq.1 h1 hp.2 h.symm
  have hQcard : Q.card = 2 * r - 2 := by
    have himg : Q.image (crank C) = Finset.Ico 1 (2 * r - 1) := by
      ext x
      simp only [mem_image, hQ, mem_filter, mem_univ, true_and, mem_Ico]
      constructor
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; omega
      · intro hx
        obtain ⟨p, hp⟩ := crank_surj hC hcard x (by omega)
        exact ⟨p, ⟨by omega, by omega⟩, hp⟩
    rw [← card_image_of_injective _ hrk, himg, Nat.card_Ico]
    omega
  have hsub : Q.image (fun p : adjPairs t β => p.1.1 % (t : ℤ)) ⊆ Finset.Ico (0 : ℤ) t := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := mem_image.1 hx
    rw [Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ (by exact_mod_cast ht.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast ht)⟩
  have := card_le_card hsub
  rw [card_image_of_injOn hcl, hQcard, Int.card_Ico] at this
  simpa using this

/-- The unique-optimum version of Theorem C (the paper's hypothesis: exactly `catalan r` exposed vertices). -/
theorem two_mul_sub_two_le_t_unique (t r : ℕ) (ht : 0 < t) (hr : 2 ≤ r) (β : Finset ℤ)
    (hC : Function.Injective fun p : adjPairs t β => p.1.1 + p.1.2)
    (hcat : catalan r ≤
      {P : Finset (adjPairs t β) | IsUniquelyExposed r (fun p => p.1.1) (fun p => p.1.2) P}.ncard) :
    2 * r - 2 ≤ t :=
  two_mul_sub_two_le_t t r ht hr β hC
    (le_trans hcat (Set.ncard_le_ncard (fun _ hP => IsUniquelyExposed.isExposed hP) (Set.toFinite _)))

end ClassesC

end TwistedSchur
