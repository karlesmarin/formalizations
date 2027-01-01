/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.Reconstruccion
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# What can be violated when one test is removed

We use the parities and all maps of `Reconstruccion`. For arbitrary switch indices, the triples of a family
that reconstructs link all labels of finite support; a connected star may fail to reconstruct. With finitely
many switches and tests, a minimum family that reconstructs allows all discrepancies of a table to be
prescribed. Natural rules are counted for the family left after any deletion. The independence is logical and
relative to this family.

## Main results

* `connected`: there is a path of tests between any two labels. No finiteness of the index is assumed.
* `star_incomplete`: the converse fails with three distinct switches.
* `minimum_iff`: the report determines a bijection exactly in the minimum case that works.
* `independent`: one can fail precisely on a given list of tests with the elementary readings fixed.
* `after_count`: removing m tests from the minimum family for r switches leaves 2^(r+m) rules.
* `kept_criterion`: reconstruction persists if and only if all tests are kept.
-/

@[expose] public section

namespace Independencia

open Finset Reconstruccion

variable {I D : Type} {P : D → Plane I}

/-- The colour may be a logical property of a reading. -/
def Flat {A : Type} (P : D → Plane I) (c : L I → A) : Prop :=
  ∀ d, c (P d).a = c (P d).b ∧ c (P d).a = c (P d).c

inductive Chain (P : D → Plane I) : L I → L I → Prop
  | stay (a) : Chain P a a
  | leg (d) : Chain P (P d).a (P d).b
  | top (d) : Chain P (P d).a (P d).c
  | back {a b} : Chain P a b → Chain P b a
  | join {a b c} : Chain P a b → Chain P b c → Chain P a c

def Connected (P : D → Plane I) : Prop := ∀ a b, Chain P a b

theorem flat_chain {A : Type} {c : L I → A} (h : Flat P c) {a b} (r : Chain P a b) :
    c a = c b := by
  induction r with
  | stay => rfl
  | leg d => exact (h d).1
  | top d => exact (h d).2
  | back _ ih => exact ih.symm
  | join _ _ r s => exact r.trans s

theorem reachable (P : D → Plane I) (x : L I) : Flat P (Chain P x) := by
  have move {a b} (r : Chain P a b) : Chain P x a = Chain P x b :=
    propext ⟨fun p => .join p r,fun q => .join q (.back r)⟩
  exact fun d => ⟨move (.leg d), move (.top d)⟩

theorem connected_iff (P : D → Plane I) :
    Connected P ↔ ∀ c : L I → Prop, Flat P c → ∀ a b, c a = c b := by
  refine ⟨fun h _ p a b => flat_chain p (h a b),?_⟩
  intro h a b
  exact Eq.mp (h _ (reachable P a) a b) (.stay a)

section Paths

variable [DecidableEq I]

/-- The effect of a single switch is taken where c holds. -/
def masked (c : L I → Prop) [DecidablePred c] (i : I) (a : L I) : B :=
  if c a then ev a (pulse i 1) else 0

theorem masked_ok {c : L I → Prop} [DecidablePred c] (h : Flat P c) (i : I) :
    Parity P (masked c i) := by
  intro d
  by_cases v : c (P d).a
  · have u := Eq.mp (h d).1 v
    have w := Eq.mp (h d).2 v
    simpa only [masked, ite_true, v, u, w] using (P d).third (pulse i 1)
  · have u := mt (Eq.mpr (h d).1) v
    have w := mt (Eq.mpr (h d).2) v
    simp [masked,v,u,w]

theorem same_member (ok : Reconstructs P) {c : L I → Prop} (h : Flat P c)
    {i : I} {a : L I} (hi : i ∈ a.val) : c (unitLabel i) = c a := by
  classical
  obtain ⟨v,hv⟩ := (criterion P).mp ok _ (masked_ok h i)
  have vec : v = pulse i (if c (unitLabel i) then 1 else 0) := by
    funext j
    have hj := hv (unitLabel j)
    by_cases q : j = i
    · subst j
      simpa [masked, pulse] using hj.symm
    · simpa [masked,pulse,q] using hj.symm
  have ha := hv a
  rw [vec] at ha
  by_cases p : c (unitLabel i) <;> by_cases q : c a <;>
    simp [p,q,masked,ev_pulse,hi] at ha ⊢

theorem flat_constant (ok : Reconstructs P) {c : L I → Prop} (h : Flat P c) (a b : L I) :
    c a = c b := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr a.property
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr b.property
  let pair : L I := ⟨{i,j},by simp⟩
  have e : c (unitLabel i) = c pair := same_member ok h (by simp [pair])
  have f : c (unitLabel j) = c pair := same_member ok h (by simp [pair])
  exact (same_member ok h hi).symm.trans (e.trans (f.symm.trans (same_member ok h hj)))

theorem connected (ok : Reconstructs P) : Connected P :=
  (connected_iff P).mpr fun _ hc => flat_constant ok hc

/-- All possible tests around a fixed reading. -/
abbrev Leaf (i : I) := {a : L I // i ∉ a.val}

def star (i : I) (d : Leaf i) : Plane I where
  a := unitLabel i
  b := d.val
  c := ⟨insert i d.val.val,by simp⟩
  third v := by
    rw [ev_unit]
    exact sum_insert d.property
  onto x y := by
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr d.val.property
    have ne : i ≠ j := fun e => d.property (Eq.mpr (congrArg (fun l => l ∈ d.val.val) e) hj)
    refine ⟨pulse i x + pulse j y,?_,?_⟩
    · simp [pulse,ne]
    · rw [ev_add, ev_pulse, ev_pulse]
      simp [d.property,hj]

theorem star_path (i : I) (a : L I) : Chain (star i) (unitLabel i) a := by
  by_cases h : i ∈ a.val
  · by_cases s : a.val.erase i = ∅
    · have e : a = unitLabel i := Subtype.ext (by
        change a.val = {i}
        rw [← insert_erase h, s]
        rfl)
      rw [e]
      exact .stay _
    · let d : Leaf i := ⟨⟨a.val.erase i,s⟩,notMem_erase _ _⟩
      have e : (star i d).c = a := Subtype.ext (insert_erase h)
      rw [← e]
      exact .top d
  · exact Chain.leg (P:=star i) (⟨a,h⟩ : Leaf i)

theorem star_connected (i : I) : Connected (star i) :=
  fun a b => .join (.back (star_path i a)) (star_path i b)

def together (j k : I) (a : L I) : B :=
  if j ∈ a.val ∧ k ∈ a.val then 1 else 0

theorem together_ok {i j k : I} (ji : j ≠ i) (ki : k ≠ i) :
    Parity (star i) (together j k) := by
  intro d
  by_cases both : j ∈ d.val.val ∧ k ∈ d.val.val <;>
    simp [star, together,unitLabel,ji,ki,both]

theorem star_incomplete {i j k : I} (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k) :
    ¬ Reconstructs (star i) := by
  intro ok
  obtain ⟨v,hv⟩ := (criterion _).mp ok _ (together_ok ji ki)
  have zero : v = 0 := by
    funext l
    have hl := hv (unitLabel l)
    have h : ¬ (j = l ∧ k = l) := fun e => jk (e.1.trans e.2.symm)
    simpa [together,unitLabel,ev,h] using hl.symm
  have wrong := hv ⟨{j,k},by simp⟩
  simp [zero,together,ev] at wrong

theorem connectivity_insufficient :
    ∃ (D : Type) (Q : D → Plane (Fin 3)), Connected Q ∧ ¬ Reconstructs Q :=
  ⟨_,star 0,star_connected _,star_incomplete (j:=1) (k:=2) (by decide) (by decide) (by decide)⟩

end Paths

open scoped Classical

/-- Given a table of bits, the first component of `report` reads the isolated switches and the second
records the failure of each equation. -/
theorem report_real (P : D → Plane I) (v : V I) :
    report P (fun a => ev a v) = (v,0) := by
  apply Prod.ext
  · exact funext fun _ => ev_unit _ _
  · funext d
    exact sub_eq_zero.mpr ((P d).third v)

theorem no_errors (P : D → Plane I) (c : L I → B) :
    Parity P c ↔ (report P c).2 = 0 := by
  constructor
  · intro h
    exact funext fun d => sub_eq_zero.mpr (h d)
  · intro h d
    exact sub_eq_zero.mp (congrFun h d)

theorem injective_iff (P : D → Plane I) :
    Function.Injective (report P) ↔ Reconstructs P := by
  rw [criterion]
  refine ⟨?_,report_injective⟩
  intro hi c hc
  let v := (report P c).1
  have he : report P c = (v,0) := Prod.ext rfl ((no_errors P c).mp hc)
  exact ⟨v,fun a => congrFun (hi (he.trans (report_real P v).symm)) a⟩

/-- The minimality criterion refers only to families that do reconstruct. -/
structure Minimum [Fintype I] [Fintype D] (P : D → Plane I) : Prop where
  good : Reconstructs P
  size : Fintype.card D = 2 ^ Fintype.card I - 1 - Fintype.card I

theorem room_for_units [Fintype I] : Fintype.card I ≤ 2 ^ Fintype.card I - 1 := by
  classical
  have inj : Function.Injective (unitLabel (I:=I)) := by
    intro i j h
    exact singleton_inj.mp (congrArg Subtype.val h)
  rw [← labels_card (I:=I)]
  exact Fintype.card_le_of_injective _ inj

theorem exact_size [Fintype I] [Fintype D] :
    Fintype.card (L I → B) = Fintype.card (V I × (D → B)) ↔
    Fintype.card D = 2 ^ Fintype.card I - 1 - Fintype.card I := by
  classical
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun]
  simp only [B, labels_card, ZMod.card, ← pow_add]
  have lt := room_for_units (I:=I)
  constructor
  · intro h
    have upper := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h.le
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h.ge
    omega
  · intro h
    congr 1
    omega

theorem minimum_iff [Fintype I] [Fintype D] (P : D → Plane I) :
    Minimum P ↔ Function.Bijective (report P) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card, injective_iff, exact_size]
  exact ⟨fun h => ⟨h.good,h.size⟩,fun h => ⟨h.1,h.2⟩⟩

theorem any_discrepancies [Fintype I] [Fintype D] (ok : Minimum P)
    (v : V I) (e : D → B) : ∃! c, report P c = (v,e) := by
  have h := (minimum_iff P).mp ok
  obtain ⟨c,hc⟩ := h.2 (v,e)
  exact ⟨c,hc,fun a ha => h.1 (ha.trans hc.symm)⟩

theorem independent [Fintype I] [Fintype D] (ok : Minimum P) (J : D → Prop)
    (v : V I) : ∃ c : L I → B, (∀ i, c (unitLabel i) = v i) ∧
    ∀ d, (c (P d).c ≠ c (P d).a + c (P d).b ↔ J d) := by
  classical
  obtain ⟨c,hc,_⟩ := any_discrepancies ok v (fun d => if J d then 1 else 0)
  refine ⟨c,fun i => congrFun (congrArg Prod.fst hc) i,?_⟩
  intro d
  have hd := congrFun (congrArg Prod.snd hc) d
  change c (P d).c - (c (P d).a + c (P d).b) = (if J d then 1 else 0) at hd
  rw [ne_eq, ← sub_eq_zero, hd]
  by_cases h : J d <;> simp [h]

/-- Exactly the tests for which K holds are kept. -/
def retain (P : D → Plane I) (K : D → Prop) (j : {d // K d}) : Plane I :=
  P j.val

def remaining (P : D → Plane I) (K : D → Prop)
    (c : {b : L I → B // Parity (retain P K) b}) : V I × ({d // ¬ K d} → B) :=
  ((report P c.val).1,fun j => (report P c.val).2 j.val)

theorem kept_zero {K : D → Prop} {c : L I → B} :
    Parity (retain P K) c ↔ ∀ d, K d → (report P c).2 d = 0 := by
  constructor
  · intro h d hd
    exact sub_eq_zero.mpr (h ⟨d,hd⟩)
  · intro h d
    exact sub_eq_zero.mp (h d.val d.property)

theorem remaining_injective (ok : Reconstructs P) (K : D → Prop) :
    Function.Injective (remaining P K) := by
  intro b c e
  apply Subtype.ext
  apply (injective_iff P).mpr ok
  have e1 := congrArg Prod.fst e
  refine Prod.ext e1 ?_
  funext d
  by_cases h : K d
  · exact ((kept_zero.mp b.property) d h).trans ((kept_zero.mp c.property) d h).symm
  · exact congrFun (congrArg Prod.snd e) ⟨d,h⟩

theorem remaining_surjective [Fintype I] [Fintype D] (ok : Minimum P) (K : D → Prop) :
    Function.Surjective (remaining P K) := by
  classical
  rintro ⟨v,u⟩
  let e : D → B := fun d => if h : K d then 0 else u ⟨d,h⟩
  obtain ⟨c,hc,_⟩ := any_discrepancies ok v e
  have good : Parity (retain P K) c := by
    apply kept_zero.mpr
    intro d hd
    rw [hc]
    simp [e,hd]
  have first := congrArg Prod.fst hc
  refine ⟨⟨c,good⟩,Prod.ext first ?_⟩
  funext d
  change (report P c).2 d.val = u d
  rw [hc]
  simp [e,d.property]

noncomputable def afterRemoval [Fintype I] [Fintype D] (ok : Minimum P) (K : D → Prop) :
    {F : Rule I {d // K d} // Natural (retain P K) F} ≃ V I × ({d // ¬ K d} → B) :=
  (naturalEquiv (retain P K)).trans
    (Equiv.ofBijective (remaining P K)
      ⟨remaining_injective ok.good K,remaining_surjective ok K⟩)

theorem after_count [Fintype I] [Fintype D] (ok : Minimum P) (K : D → Prop) :
    Nat.card {F : Rule I {d // K d} // Natural (retain P K) F} =
      2 ^ (Fintype.card I + Nat.card {d // ¬ K d}) := by
  classical
  rw [Nat.card_congr (afterRemoval ok K), Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Nat.card_eq_fintype_card]
  simp only [B, ZMod.card, pow_add]

theorem kept_criterion [Fintype I] [Fintype D] (ok : Minimum P) (K : D → Prop) :
    Reconstructs (retain P K) ↔ ∀ d, K d := by
  rw [criterion]
  constructor
  · intro h d
    by_contra hd
    obtain ⟨c,_,test⟩ := independent ok (fun e => ¬ K e) 0
    have hc : Parity (retain P K) c := by
      intro j
      exact not_not.mp fun ne => (test j).mp ne j.property
    obtain ⟨v,hv⟩ := h _ hc
    apply (test d).mpr hd
    rw [hv,hv,hv]
    exact (P d).third v
  · intro h c hc
    exact (criterion _).mp ok.good c (fun d => hc ⟨d,h d⟩)

end Independencia
