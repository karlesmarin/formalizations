/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.EnsayosObservacion.Mitades
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Four languages from the same observations

The observations are exactly the parity lists of `Mitades`. Successor, integer halving and reset to
the same hidden origin are allowed there. The finite Boolean questions, those that always admit an
answer, those that admit certificates for yes, and the measurable ones form a chain of strict
inclusions. The last family contains every set of natural numbers. This language of observations has
no quantification over new variables, does not assume that a presentation of an open set is
effective, and does not formalize geometric logic in general.

## Main results

* `finite_bool`: finiteness of the formula is a common bound of halvings per trial.
* `normal_form`: a disjunction of records of halvings suffices for every open set.
* `policy_iff`: for answers of any type, a strategy exists exactly for locally constant questions.
* `strict_chain`: three witnesses separate the four families of Boolean questions.
-/

@[expose] public section

namespace Observaciones

open Mitades Set
open scoped MeasureTheory Topology

variable {n m k : ℕ} {S : Set ℕ} {A : Type}

/-- A basic datum is to have obtained the whole list of lights shown when a given finite word
is run. -/
def event (w : List Move) (l : List ℕ) : Set ℕ := {n | signals n n w = l}

def tests : Set (Set ℕ) := {S | ∃ w l, S = event w l}

/-- Finite conjunctions and arbitrary disjunctions. No primitive questions about the hidden
number are declared. -/
@[instance_reducible] def lens : TopologicalSpace ℕ :=
  TopologicalSpace.generateFrom tests

/-- Complements and countable unions of the same questions. -/
@[instance_reducible] def measurable : MeasurableSpace ℕ :=
  MeasurableSpace.generateFrom tests

def window (k n : ℕ) : Set ℕ := {m | Same k n m}

def InteriorTest (S : Set ℕ) : Prop :=
  ∀ n ∈ S, ∃ k, window k n ⊆ S

theorem centre (k n : ℕ) : n ∈ window k n := Nat.ModEq.refl _

theorem atomic (k n : ℕ) : window k n ∈ tests := by
  refine ⟨halves k, signals n n (halves k),?_⟩
  ext m
  exact (read_halves n m n m k).symm.trans eq_comm

theorem test_inside (h : S ∈ tests) : InteriorTest S := by
  obtain ⟨w,l,rfl⟩ := h
  intro n hn
  refine ⟨w.length,fun m hm => ?_⟩
  have e : signals n n w = signals m m w :=
    shadow (feasible w le_rfl le_rfl) hm hm
  exact e.symm.trans hn

theorem meet_inside {T : Set ℕ} (h : InteriorTest S) (g : InteriorTest T) :
    InteriorTest (S ∩ T) := by
  intro n hn
  obtain ⟨i,hi⟩ := h n hn.1
  obtain ⟨j,hj⟩ := g n hn.2
  exact ⟨max i j,fun _ e => ⟨hi (smaller e (le_max_left _ _)),
    hj (smaller e (le_max_right _ _))⟩⟩

theorem inside (h : IsOpen[lens] S) : InteriorTest S := by
  change TopologicalSpace.GenerateOpen tests S at h
  induction h with
  | basic _ h => exact test_inside h
  | univ => exact fun _ _ => ⟨0, subset_univ _⟩
  | inter _ _ _ _ ih ig => exact meet_inside ih ig
  | sUnion C _ ih =>
    rintro n ⟨T,ht,hn⟩
    obtain ⟨k,hk⟩ := ih T ht n hn
    exact ⟨k,hk.trans (subset_sUnion_of_mem ht)⟩

/-- Every positive statement is a disjunction of records of halvings alone, even though the
original trials use all three operations. -/
def pieces (S : Set ℕ) : Set (Set ℕ) :=
  {T | T ⊆ S ∧ ∃ k n, T = window k n}

theorem union_windows (h : InteriorTest S) : S = ⋃₀ pieces S := by
  ext n
  constructor
  · intro hn
    obtain ⟨k,hk⟩ := h n hn
    exact ⟨window k n,⟨hk,k,n,rfl⟩,centre k n⟩
  · rintro ⟨T,ht,hn⟩
    exact ht.1 hn

theorem positive_iff (S : Set ℕ) : IsOpen[lens] S ↔ InteriorTest S := by
  refine ⟨inside,fun h => ?_⟩
  change TopologicalSpace.GenerateOpen tests S
  rw [union_windows h]
  apply TopologicalSpace.GenerateOpen.sUnion
  rintro T ⟨_,k,n,rfl⟩
  exact .basic _ (atomic k n)

theorem normal_form (S : Set ℕ) : IsOpen[lens] S ↔ S = ⋃₀ pieces S := by
  refine ⟨fun h => union_windows (inside h),?_⟩
  intro eq
  apply (positive_iff _).mpr
  intro n hn
  have g : n ∈ ⋃₀ pieces S := eq ▸ hn
  obtain ⟨T,⟨le,k,x,rfl⟩,e⟩ := g
  exact ⟨k,fun m hm => le (Nat.ModEq.trans e hm)⟩

theorem test_complement (h : S ∈ tests) : IsOpen[lens] Sᶜ := by
  obtain ⟨w,l,rfl⟩ := h
  refine (positive_iff _).mpr fun n hn => ⟨w.length,?_⟩
  intro m hm yes
  exact hn ((shadow (feasible w le_rfl le_rfl) hm hm).trans yes)

theorem separated {n m : ℕ} (ne : n ≠ m) : ∃ k, m ∉ window k n := by
  obtain ⟨k,hk⟩ := apart ne
  exact ⟨k,fun hm => hk ((read_halves _ _ _ _ _).mpr hm)⟩

theorem not_point (n : ℕ) : ¬ IsOpen[lens] ({n} : Set ℕ) := by
  intro h
  obtain ⟨k,p⟩ := inside h n rfl
  have e : n+2^(k+1)=n := p (neighbour k n)
  simp at e

theorem complement_point (n : ℕ) : IsOpen[lens] ({n} : Set ℕ)ᶜ := by
  apply (positive_iff _).mpr
  intro m hm
  obtain ⟨k,p⟩ := separated (show m ≠ n from hm)
  exact ⟨k,by rintro x hx rfl; exact p hx⟩

def Task (Q : ℕ → A) : Prop := ∃ (M : Type) (p : Policy A M), Solves p Q

/-- The explicit topology instance is the one the experiments see. The usual discrete topology
of `ℕ` would give a false statement. -/
theorem policy_iff (Q : ℕ → A) :
    Task Q ↔ @IsLocallyConstant ℕ A lens Q := by
  rw [Task, criterion]
  constructor
  · intro h T
    apply (positive_iff _).mpr
    intro n hn
    obtain ⟨k,hk⟩ := h n
    refine ⟨k,fun m hm => ?_⟩
    change Q m ∈ T
    rw [← hk m hm]
    exact hn
  · intro lc n
    obtain ⟨k,hk⟩ := inside (lc {Q n}) n rfl
    exact ⟨k,fun m hm => (show Q m = Q n from hk hm).symm⟩

open scoped Classical

/-- Deciding both outcomes is more demanding than having a disjunction of finite proofs for the
positive answers. -/
theorem both (S : Set ℕ) [DecidablePred (· ∈ S)] :
    Task (fun n => decide (n ∈ S)) ↔ IsOpen[lens] S ∧ IsOpen[lens] Sᶜ := by
  constructor
  · intro h
    have hc := (policy_iff _).mp h
    have yes := hc {true}
    have no := hc {false}
    have p : (fun n => decide (n ∈ S)) ⁻¹' ({true} : Set Bool) = S := by
      ext n
      simp
    have q : (fun n => decide (n ∈ S)) ⁻¹' ({false} : Set Bool) = Sᶜ := by
      ext n
      simp
    exact ⟨p ▸ yes,q ▸ no⟩
  · rintro ⟨yes,no⟩
    apply (criterion _).mpr
    intro n
    by_cases h : n ∈ S
    · obtain ⟨k,hk⟩ := inside yes n h
      refine ⟨k,fun m hm => ?_⟩
      simp [h,show m ∈ S from hk hm]
    · obtain ⟨k,hk⟩ := inside no n h
      refine ⟨k,fun m hm => ?_⟩
      simp [h,show m ∉ S from hk hm]

theorem all_details (n : ℕ) : ({n} : Set ℕ) = ⋂ k, window k n := by
  ext m
  rw [mem_singleton_iff,mem_iInter]
  refine ⟨?_,?_⟩
  · rintro rfl k
    exact centre _ _
  intro h
  by_contra ne
  obtain ⟨k,no⟩ := separated (Ne.symm ne)
  exact no (h k)

theorem measurable_point (n : ℕ) : MeasurableSet[measurable] ({n} : Set ℕ) := by
  rw [all_details]
  exact MeasurableSet.iInter fun k => MeasurableSpace.measurableSet_generateFrom (atomic k n)

theorem all_sets (S : Set ℕ) : MeasurableSet[measurable] S := by
  let : MeasurableSpace ℕ := measurable
  let : MeasurableSingletonClass ℕ := ⟨measurable_point⟩
  exact (Set.to_countable S).measurableSet

theorem sigma_top : measurable = ⊤ :=
  eq_top_iff.mpr fun S _ => all_sets S

theorem three_levels (n : ℕ) :
    MeasurableSet[measurable] ({n} : Set ℕ) ∧
    ¬ IsOpen[lens] ({n} : Set ℕ) ∧ IsOpen[lens] ({n} : Set ℕ)ᶜ ∧
    ¬ Task (fun m => decide (m ∈ ({n} : Set ℕ)ᶜ)) := by
  have fail := not_point n
  exact ⟨measurable_point n,fail,complement_point n,
    fun h => fail (by simpa only [compl_compl] using ((both ({n} : Set ℕ)ᶜ).mp h).2)⟩

theorem all_questions_measurable (Q : ℕ → A) (S : Set A) :
    MeasurableSet[measurable] (Q ⁻¹' S) := all_sets _

theorem no_uniform_modulus :
    @IsLocallyConstant ℕ Bool lens question ∧ ¬ ∃ k, ∀ n, Stable question k n := by
  refine ⟨(policy_iff _).mp ⟨_,toggle,toggle_solves⟩,?_⟩
  rintro ⟨k,h⟩
  obtain ⟨M,p,g⟩ := (optimal question (fun _ => k)).mpr h
  exact unbounded ⟨k,M,p,g⟩

/-- Finite Boolean fragment. Conjunctions are expressed with negation and disjunction. Each atom
requires a given list of signals. -/
inductive FiniteTest : Set ℕ → Prop where
  | basic {S : Set ℕ} (h : S ∈ tests) : FiniteTest S
  | empty : FiniteTest ∅
  | compl {S : Set ℕ} (h : FiniteTest S) : FiniteTest Sᶜ
  | union {S T : Set ℕ} (h : FiniteTest S) (g : FiniteTest T) : FiniteTest (S ∪ T)

def Fixed (S : Set ℕ) (k : ℕ) : Prop :=
  ∀ n m, Same k n m → (n ∈ S ↔ m ∈ S)

theorem finite_bound (h : FiniteTest S) : ∃ k, Fixed S k := by
  induction h with
  | basic h =>
    obtain ⟨w,l,rfl⟩ := h
    refine ⟨w.length,fun n m e => ?_⟩
    change signals n n w = l ↔ signals m m w = l
    rw [shadow (feasible w le_rfl le_rfl) e e]
  | empty => exact ⟨0,fun _ _ _ => Iff.rfl⟩
  | compl _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k,fun n m e => not_congr (hk n m e)⟩
  | union _ _ ih ig =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := ig
    exact ⟨max i j,fun n m e => or_congr (hi n m (smaller e (le_max_left _ _)))
      (hj n m (smaller e (le_max_right _ _)))⟩

/-- One only has to choose among finitely many possible records. -/
def listing (S : Set ℕ) (k t : ℕ) : Set ℕ :=
  {m | ∃ r : ℕ, r < t ∧ r ∈ S ∧ m ∈ window k r}

theorem finite_listing (S : Set ℕ) (k t : ℕ) : FiniteTest (listing S k t) := by
  induction t with
  | zero =>
    have e : listing S k 0 = ∅ := by ext m; simp [listing]
    exact e.symm ▸ FiniteTest.empty
  | succ t ih =>
    by_cases h : t ∈ S
    · have e : listing S k (t+1) = listing S k t ∪ window k t := by
        ext m
        constructor
        · rintro ⟨r,l,p,q⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with ht|rfl
          · exact .inl ⟨r,ht,p,q⟩
          · exact .inr q
        · rintro (⟨r,l,p,q⟩|q)
          · exact ⟨r,by omega,p,q⟩
          · exact ⟨t,by omega,h,q⟩
      rw [e]
      exact .union ih (.basic (atomic _ _))
    · have e : listing S k (t+1) = listing S k t := by
        ext m
        constructor
        · rintro ⟨r,l,p,q⟩
          have ne : r ≠ t := fun v => h (v ▸ p)
          exact ⟨r,by omega,p,q⟩
        · rintro ⟨r,l,p,q⟩
          exact ⟨r,by omega,p,q⟩
      rw [e]
      exact ih

theorem finite_iff (S : Set ℕ) : FiniteTest S ↔ ∃ k, Fixed S k := by
  refine ⟨finite_bound,?_⟩
  rintro ⟨k,h⟩
  have e : S = listing S k (2^(k+1)) := by
    ext m
    constructor
    · intro hm
      have g : Same k (m % 2^(k+1)) m := Nat.mod_modEq _ _
      exact ⟨_,Nat.mod_lt m (Nat.pow_pos (by decide : 0 < 2)),(h _ _ g).mpr hm,g⟩
    · rintro ⟨r,_,p,q⟩
      exact (h _ _ q).mp p
  rw [e]
  exact finite_listing _ _ _

theorem finite_bool (Q : ℕ → Bool) :
    FiniteTest {n | Q n = true} ↔ ∃ (k : ℕ) (M : Type) (p : Policy Bool M),
      Within p Q (fun _ => k) := by
  rw [finite_iff]
  apply exists_congr
  intro k
  rw [optimal]
  constructor
  · intro h n m e
    have g : Q n = true ↔ Q m = true := h _ _ e
    exact Bool.eq_iff_iff.mpr g
  · intro h n m e
    change Q n = true ↔ Q m = true
    rw [h n m e]

theorem local_not_finite :
    Task question ∧ ¬ FiniteTest {n | question n = true} :=
  ⟨⟨_,toggle,toggle_solves⟩,fun h => unbounded ((finite_bool question).mp h)⟩

def finitary : Set (Set ℕ) := {S | FiniteTest S}

def decidableCases : Set (Set ℕ) := {S | IsOpen[lens] S ∧ IsOpen[lens] Sᶜ}

def positiveCases : Set (Set ℕ) := {S | IsOpen[lens] S}

def sigmaCases : Set (Set ℕ) := {S | MeasurableSet[measurable] S}

theorem finite_open (h : FiniteTest S) : IsOpen[lens] S := by
  obtain ⟨k,hk⟩ := finite_bound h
  exact (positive_iff _).mpr fun n hn => ⟨k,fun m hm => (hk n m hm).mp hn⟩

theorem finite_strict : finitary ⊂ decidableCases := by
  refine ⟨fun _ h => ⟨finite_open h,finite_open (.compl h)⟩,fun reverse => ?_⟩
  apply local_not_finite.2
  apply reverse
  have h := (policy_iff _).mp local_not_finite.1
  exact ⟨h {true}, h ({true} : Set Bool)ᶜ⟩

theorem positive_strict : decidableCases ⊂ positiveCases := by
  refine ⟨fun _ h => h.1,fun reverse => ?_⟩
  have bad : ({0} : Set ℕ)ᶜ ∈ decidableCases := reverse (complement_point 0)
  exact not_point 0 (by simpa only [compl_compl] using bad.2)

theorem sigma_strict : positiveCases ⊂ sigmaCases :=
  ⟨fun _ _ => all_sets _,fun reverse => not_point 0 (reverse (measurable_point 0))⟩

/-- The same family of records. The witnesses of the three strict inclusions are, in order, the
parity of the first zero, the positive numbers and the origin zero. -/
theorem strict_chain :
    finitary ⊂ decidableCases ∧ decidableCases ⊂ positiveCases ∧
    positiveCases ⊂ sigmaCases ∧ sigmaCases = Set.univ :=
  ⟨finite_strict,positive_strict,sigma_strict,Set.eq_univ_of_forall all_sets⟩

end Observaciones
