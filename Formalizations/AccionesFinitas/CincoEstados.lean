/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.Aridades
public import Mathlib.Data.Fintype.Option

/-!
# Two copies of a reading and a fixed state

One object is added to the transitive panel of `Aridades`. In every finite arity, four maps, besides those
already admitted, force the translated projections and determine the answer on the new object completely.
Compatibility with all arrows is required, and sufficiency of those projections is checked. The lower bound
for a single added object is treated separately.

## Main results

* `no_bit`: the fixed state prevents a map to the active reading.
* `determined`: the rule on the one-bit object fixes at most one extension.
* `rectangular`: two columns with equal answers allow their entries to be mixed.
* `five_states`: classification of all rules on the extended panel.
* `blocks_three`: the translated ternary sum has no extension.
-/

@[expose] public section

namespace CincoEstados

open Aridades Finset Function

variable {I J X : Type} {C : SetOf I} {F : Family C J}

/-- All arrows in both directions and all endomorphisms of the added object. -/
structure Extra (F : Family C J) (m : V I → X → X) (G : Op J X) : Prop where
  base : Natural C F
  into : ∀ T t h, Respects (step T) m h → Comm (F T t) G h
  out : ∀ T t h, Respects m (step T) h → Comm G (F T t) h
  self : ∀ h, Respects m m h → Comm G G h

theorem projection {m : V I → X → X} {G : Op J X} {j : J} {v : V I}
    (p : ∀ T t (x : J → T.X), F T t x = step T v (x j))
    (q : ∀ x, G x = m v (x j)) : Extra F m G := by
  constructor
  · intro T U t u f hf x
    rw [p,p]
    exact hf _ _
  · intro T t f hf x
    rw [p,q]
    exact hf _ _
  · intro T t f hf x
    rw [q,p]
    exact hf _ _
  · intro f hf x
    rw [q,q]
    exact hf _ _

/- Coordinates by the two readings of the same object. The first copy is the diagonal, the second the
anti-diagonal. No reading of the fixed point can return a bit of the one-bit object if it has an active
switch. -/
abbrev W := Option (B × B)

def act (a : V I →+ B) (v : V I) : W → W
  | none => none
  | some (x,y) => some (x + a v, y + a v)

theorem size : Fintype.card W = 5 := by
  simp [W,B,ZMod.card]

theorem action (a : V I →+ B) :
    (∀ x, act a 0 x = x) ∧ (∀ v w x, act a v (act a w x) = act a (v+w) x) := by
  constructor
  · rintro (_|⟨x,y⟩) <;> simp [act]
  · rintro v w (_|⟨x,y⟩) <;> simp [act,add_comm (a v),add_assoc]

theorem no_bit {a : V I →+ B} (surj : Surjective a) :
    ¬ ∃ h : W → B, Respects (act a) (step (single a)) h := by
  obtain ⟨v,hv⟩ := surj 1
  rintro ⟨h,hh⟩
  have e : h none = h none + a v := hh v none
  simp [hv] at e

def put (x : B) : W := some (x,x)

def left : W → W
  | none => none
  | some p => put p.1

def right : W → W
  | none => none
  | some p => put p.2

def erase : W → W
  | none => none
  | some (b,c) => if b = c then put b else none

def liftPair : W → B × B
  | none => (0,1)
  | some (x,y) => (x,y)

theorem maps (a : V I →+ B) :
    Respects (step (single a)) (act a) put ∧
    Respects (act a) (act a) left ∧ Respects (act a) (act a) right ∧
    Respects (act a) (act a) erase := by
  refine ⟨fun _ _ => rfl,?_,?_,?_⟩
  · rintro v (_|⟨x,y⟩) <;> rfl
  · rintro v (_|⟨x,y⟩) <;> rfl
  · rintro v (_|⟨x,y⟩)
    · rfl
    by_cases h : x = y <;> simp [act,erase,put,h]

theorem joint (x y : W) (u : left x = left y) (v : right x = right y) : x = y := by
  rcases x with _|⟨a,b⟩ <;> rcases y with _|⟨c,d⟩ <;> simp_all [left,right,put]

/-- Four equations. The whole upper bound follows from them. -/
structure Tests (f : Op J B) (G : Op J W) : Prop where
  embed : Comm f G put
  first : Comm G G left
  second : Comm G G right
  forget : Comm G G erase

variable {a : V I →+ B} {f : Op J B} {G H : Op J W}

theorem tested (s : C (single a)) (e : Extra F (act a) G) :
    Tests (F _ s) G := by
  obtain ⟨i,l,r,d⟩ := maps a
  exact ⟨e.into _ s _ i,e.self _ l,e.self _ r,e.self _ d⟩

theorem matrix (t : Tests f G) (x y : J → B) :
    G (fun j => some (x j,y j)) = some (f x,f y) := by
  apply joint
  · exact (t.first _).trans (t.embed x).symm
  · exact (t.second _).trans (t.embed y).symm

theorem preimage_left (x : W) : erase (some (liftPair (left x))) = left x := by
  rcases x with _|⟨b,c⟩ <;> simp [liftPair,left,erase,put]

theorem preimage_right (x : W) : erase (some (liftPair (right x))) = right x := by
  rcases x with _|⟨b,c⟩ <;> simp [liftPair,right,erase,put]

theorem erased (t : Tests f G) (x : J → W) (inRange : ∀ j, erase (some (liftPair (x j))) = x j) :
    G x = erase (some (f (fun j => (liftPair (x j)).1),f (fun j => (liftPair (x j)).2))) := by
  rw [← matrix t,t.forget]
  exact congrArg G (funext fun j => (inRange j).symm)

theorem determined (t : Tests f G) (u : Tests f H) : G = H := by
  funext x
  apply joint
  · rw [t.first,u.first]
    exact (erased t _ (fun j => preimage_left (x j))).trans
      (erased u _ (fun j => preimage_left (x j))).symm
  · rw [t.second,u.second]
    exact (erased t _ (fun j => preimage_right (x j))).trans
      (erased u _ (fun j => preimage_right (x j))).symm

theorem matrix_rule (t : Tests f G) (x y z w : J → B)
    (same : ∀ j, erase (some (x j,y j)) = erase (some (z j,w j))) :
    erase (some (f x,f y)) = erase (some (f z,f w)) := by
  rw [← matrix t,← matrix t,t.forget,t.forget]
  exact congrArg G (funext same)

theorem diagonal (x y : B) : erase (some (x,x)) = erase (some (y,y)) ↔ x = y := by
  simp [erase,put]

/-- If two columns receive the same answer, mixing their entries one by one does not change the
answer. -/
theorem rectangular (t : Tests f G) {x y : J → B} (same : f x = f y)
    (b : J → Bool) : f (fun j => if b j then x j else y j) = f x := by
  let z : J → B := fun j => if b j then x j else y j
  let w : J → B := fun j => if b j then y j else x j
  have eq := matrix_rule t z w x y (fun j => by
    cases hj : b j <;> simp [z,w,hj,erase]
    by_cases h : x j = y j
    · simp [h]
    · simp [h,Ne.symm h])
  rw [← same] at eq
  by_cases e : f z = f w
  · rw [← e] at eq
    exact (diagonal _ _).mp eq
  · simp [erase,e,put] at eq

theorem single_support (t : Tests f G) {S : Finset J} {d : B}
    (law : ∀ x, f x = d + ∑ j ∈ S, x j) : S.card ≤ 1 := by
  classical
  by_contra! hcard
  obtain ⟨i,hi,k,hk,diff⟩ := one_lt_card.mp hcard
  have read (j : J) (h : j ∈ S) : ∑ l ∈ S, delta j l = 1 := by
    simp [delta,h]
  have eq : f 0 = f (delta i + delta k) := by
    rw [law,law]
    simp only [Pi.zero_apply, Pi.add_apply,sum_add_distrib,read i hi,read k hk,twice,
      sum_const_zero]
  let b : J → Bool := fun l => decide (l ≠ i)
  have cut : (fun l => if b l then (0 : V J) l else (delta i + delta k) l) = delta i := by
    funext l
    by_cases h : l = i <;> simp [b,delta,h,diff]
  have bad := rectangular t eq b
  rw [cut,law,law,read i hi] at bad
  simp at bad

theorem five_states [Nontrivial I] [Fintype J] (P : Panel C) (s : C (single a)) :
    Extra F (act a) G ↔
      ∃ (j : J) (v : V I), (∀ T t (x : J → T.X), F T t x = step T v (x j)) ∧
        ∀ x, G x = act a v (x j) := by
  constructor
  · intro eg
    obtain ⟨S,v,odd,h⟩ := normal P eg.base
    have le := single_support (tested s eg) (S := S) (d := a v)
      (fun x => congrFun (h _ s) x)
    rw [Nat.odd_iff] at odd
    obtain ⟨j,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    have p : ∀ T t (x : J → T.X), F T t x = step T v (x j) := by
      intro T t x
      rw [h]
      simp [affine,step,add_comm]
    let H : Op J W := fun x => act a v (x j)
    have eh : Extra F (act a) H := projection p (fun _ => rfl)
    have eq := determined (tested s eg) (tested s eh)
    exact ⟨j,v,p,fun x => congrFun eq x⟩
  · rintro ⟨j,v,p,q⟩
    exact projection p q

theorem blocks_three [Nontrivial I] (P : Panel C) (s : C (single a)) (v : V I) :
    let F₃ : Family C (Fin 3) := fun T _ => affine univ v T
    Natural C F₃ ∧ ¬ ∃ G, Extra F₃ (act a) G := by
  intro F₃
  obtain ⟨nat,bad⟩ := three P v
  refine ⟨nat,?_⟩
  rintro ⟨G,eg⟩
  obtain ⟨j,w,p,_⟩ := (five_states P s).mp eg
  exact bad ⟨j,w,fun T t x => (p T t x).trans (add_comm _ _)⟩

end CincoEstados
