/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Operations that survive a change of states in a finite action

For a finite group G we study all its actions on finite types, with all equivariant maps or with the injective
ones. A rule returns an element of the underlying type and is not required to be equivariant on each object.
The case of all maps is Yoneda applied to the free action. For injections we use the representation of the
orbit of each point.

## Main results

* `allEquiv`: for every finite arity I one chooses an input and an element of G.
* `embeddingsEquiv`: for one input and injections one chooses a class in G/H for each subgroup H.
* `branch_injection`, `fails_on_quotient`: a conditional rule passes the inclusions and fails on a quotient
  from four points to two.
-/

@[expose] public section

namespace Naturalidad

open Function MulAction

section AnyArity

variable (G : Type) [Group G] (I : Type)

/-- Inputs are indexed by I. The action on X is passed as an argument, so that one type may carry
    several actions. -/
abbrev Rule := ∀ (X : Type) [Finite X] [MulAction G X], (I → X) → X

def Transports (F : Rule G I) : Prop :=
  ∀ {X Y : Type} [Finite X] [Finite Y] [MulAction G X] [MulAction G Y]
    (h : X → Y), (∀ g : G, ∀ x, h (g • x) = g • h x) →
    ∀ x, h (F X x) = F Y (fun i => h (x i))

@[instance_reducible] def freeAction : MulAction G (G × I) where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul g k p := Prod.ext (mul_assoc g k p.1) rfl

def term (p : G × I) : Rule G I := fun _ _ _ x => p.1 • x p.2

theorem term_transports (p : G × I) : Transports G I (term G I p) :=
  fun _ eqv _ => eqv _ _

variable [Finite G] [Finite I]

def atFree (F : Rule G I) : G × I :=
  letI := freeAction G I
  F (G × I) (fun i => (1, i))

theorem atFree_term (p : G × I) : atFree G I (term G I p) = p :=
  Prod.ext (mul_one p.1) rfl

theorem determined (F : Rule G I) (ok : Transports G I F) :
    term G I (atFree G I F) = F := by
  funext X fX actX x
  let _ := freeAction G I
  let h : G × I → X := fun p => p.1 • x p.2
  have eqv : ∀ g : G, ∀ p, h (g • p) = g • h p :=
    fun g p => mul_smul g p.1 (x p.2)
  have gen : (fun i => h (1, i)) = x := funext (fun i => one_smul G (x i))
  have key := ok h eqv (fun i => (1, i))
  rw [gen] at key
  exact key

/-- Concrete form of the Yoneda lemma in this category of finite actions. -/
def allEquiv : {F : Rule G I // Transports G I F} ≃ G × I where
  toFun F := atFree G I F.val
  invFun p := ⟨term G I p, term_transports G I p⟩
  left_inv F := Subtype.ext (determined G I F.val F.property)
  right_inv := atFree_term G I

end AnyArity

section Injections

variable (G : Type) [Group G]

abbrev Unary := ∀ (X : Type) [Finite X] [MulAction G X], X → X

def AlongEmbeddings (F : Unary G) : Prop :=
  ∀ {X Y : Type} [Finite X] [Finite Y] [MulAction G X] [MulAction G Y]
    (h : X → Y), Injective h → (∀ g : G, ∀ x, h (g • x) = g • h x) →
    ∀ x, h (F X x) = F Y (h x)

abbrev Choices := (H : Subgroup G) → G ⧸ H

/-- For each stabiliser a representative of the prescribed class is taken. The proof of the inverse shows
    that the chosen class is recovered. -/
noncomputable def rep (C : Choices G) (H : Subgroup G) : G := (C H).out

noncomputable def fromChoices (C : Choices G) : Unary G :=
  fun _ _ _ x => rep G C (stabilizer G x) • x

theorem same_stabilizer {X Y : Type} [MulAction G X] [MulAction G Y]
    (h : X → Y) (inj : Injective h) (eqv : ∀ g : G, ∀ x, h (g • x) = g • h x)
    (x : X) : stabilizer G (h x) = stabilizer G x := by
  ext g
  change g • h x = h x ↔ g • x = x
  rw [← eqv, inj.eq_iff]

theorem choices_transport (C : Choices G) : AlongEmbeddings G (fromChoices G C) := by
  intro X Y _ _ _ _ h inj eqv x
  change h (rep G C (stabilizer G x) • x) = rep G C (stabilizer G (h x)) • h x
  rw [same_stabilizer G h inj eqv x, eqv]

variable [Finite G]

def readChoices (F : Unary G) : Choices G :=
  fun H => F (G ⧸ H) ((1 : G) : G ⧸ H)

theorem read_after_act (C : Choices G) : readChoices G (fromChoices G C) = C := by
  funext H
  change rep G C (stabilizer G ((1 : G) : G ⧸ H)) • ((1 : G) : G ⧸ H) = C H
  rw [stabilizer_quotient, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  exact QuotientGroup.out_eq' (C H)

theorem act_after_read (F : Unary G) (ok : AlongEmbeddings G F) :
    fromChoices G (readChoices G F) = F := by
  funext X _ _ x
  have ev := ok (ofQuotientStabilizer G x) (injective_ofQuotientStabilizer G x)
    (ofQuotientStabilizer_smul G x) (QuotientGroup.mk (1 : G))
  rw [ofQuotientStabilizer_mk, one_smul] at ev
  let v := readChoices G F (stabilizer G x)
  calc
    v.out • x = ofQuotientStabilizer G x (QuotientGroup.mk v.out) := rfl
    _ = ofQuotientStabilizer G x v := by rw [QuotientGroup.out_eq']
    _ = F X x := ev

/-- The subgroups are concrete, without passing to the quotient by conjugacy. -/
noncomputable def embeddingsEquiv : {F : Unary G // AlongEmbeddings G F} ≃ Choices G where
  toFun F := readChoices G F.val
  invFun C := ⟨fromChoices G C, choices_transport G C⟩
  left_inv F := Subtype.ext (act_after_read G F.val F.property)
  right_inv := read_after_act G

end Injections

section Branch

/-- The explicit branching rule. -/
def branch {X : Type} [DecidableEq X] (a b : X → X) (x : X) : X :=
  if a x = x then b x else x

theorem branch_injection {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {a b : X → X} {c d : Y → Y} {h : X → Y}
    (inj : Injective h) (ha : Semiconj h a c) (hb : Semiconj h b d) (x : X) :
    h (branch a b x) = branch c d (h x) := by
  by_cases test : a x = x
  · have eq : c (h x) = h x := (ha x).symm.trans (congrArg h test)
    rw [branch, ite_eq_left test, branch, ite_eq_left eq, hb x]
  · have ne : c (h x) ≠ h x := fun e => test (inj ((ha x).trans e))
    rw [branch, ite_eq_right test, branch, ite_eq_right ne]

abbrev Pair := Bool × Bool
def a (x : Pair) : Pair := (!x.1, x.2)
def b (x : Pair) : Pair := (x.1, !x.2)
def collapse (x : Pair) : Bool := x.2

theorem square_and_pair :
    (∀ x y : Bool, a (a (x,y)) = (x,y)) ∧
    (∀ x y : Bool, b (b (x,y)) = (x,y)) ∧
    (∀ x y : Bool, a (b (x,y)) = b (a (x,y))) ∧
    (∀ z : Bool, id (id z) = z ∧ (!(!z)) = z ∧ id (!z) = !(id z)) ∧
    Surjective collapse ∧ Semiconj collapse a id ∧ Semiconj collapse b Bool.not := by
  refine ⟨?_, ?_, ?_, ?_, fun z => ⟨(false,z), rfl⟩, fun _ => rfl, fun _ => rfl⟩ <;>
    decide +kernel

theorem fails_on_quotient :
    collapse (branch a b (false, false)) ≠ branch id Bool.not (collapse (false, false)) := by
  decide +kernel

/-- A pair without a distinguished point has a fixed-point-free automorphism. The obstruction is checked
    on that object. -/
theorem symmetric_pair :
    Bijective Bool.not ∧ ¬ (∃ x : Bool, (!x) = x) :=
  ⟨(show Involutive Bool.not by intro x; cases x <;> rfl).bijective, by decide +kernel⟩

end Branch

end Naturalidad
