/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.Aridades
public import Formalizations.AccionesFinitas.Reconstruccion

/-!
# Separating operations from common laws

Links `Reconstruccion` and `Aridades` with the same switches, states and maps. A panel of minimum size for
unary recovery, together with three copies of one reading as a single object, recovers exactly the translated
projections in every finite arity. For r ≥ 3 it satisfies a positive sequent which fails in the regular
action, and a finite action where it fails needs at least 2^r states. The interpretation in sets is
formalized, without a syntactic derivation. The minimum size refers to the initial unary design with all
one-bit objects and the two-bit auxiliaries.

## Main results

* `panel`: the panel hypothesis holds for every reconstructing family of two-bit objects.
* `linked`: over the minimum design, adding three copies recovers the translated projections.
* `small_action`: a point of an action smaller than the group has a nontrivial stabiliser.
* `operations_not_laws`: operations are recovered in all finite arities while inference of sequents may fail.
-/

@[expose] public section

namespace PanelMinimo

open Finset Function Aridades
open scoped Classical

variable {I D J : Type}

def eval (a : Reconstruccion.L I) : V I →+ B where
  toFun := Reconstruccion.ev a
  map_zero' := by simp [Reconstruccion.ev]
  map_add' := Reconstruccion.ev_add a

def table (p : Reconstruccion.Plane I) : Obj I where
  X := B × B
  two x := Prod.ext (twice x.1) (twice x.2)
  e := (eval p.a).prod (eval p.b)

def catalog (P : D → Reconstruccion.Plane I) : Aridades.SetOf I :=
  fun T => (∃ a, T = single (eval a)) ∨ (∃ d, T = table (P d))

variable (P : D → Reconstruccion.Plane I)

theorem lamp (a : Reconstruccion.L I) : catalog P (single (eval a)) :=
  Or.inl ⟨a,rfl⟩

theorem pair (d : D) : catalog P (table (P d)) :=
  Or.inr ⟨d,rfl⟩

theorem on_units (i : I) : catalog P (single (coord i)) := by
  have e : coord i = eval (Reconstruccion.unitLabel i) := by
    exact AddMonoidHom.ext fun x => (Reconstruccion.ev_unit i x).symm
  rw [e]
  exact lamp _ _

theorem on_pairs (i k : I) (ne : i ≠ k) : catalog P (single (coord i + coord k)) := by
  let a : Reconstruccion.L I := ⟨{i,k},by simp⟩
  have e : coord i + coord k = eval a := by
    apply AddMonoidHom.ext
    intro x
    change x i + x k = Reconstruccion.ev a x
    simp [Reconstruccion.ev,a,ne]
  rw [e]
  exact lamp _ _

theorem transitive (T : Obj I) (t : catalog P T) : Surjective T.e := by
  rcases t with ⟨a,rfl⟩ | ⟨d,rfl⟩
  · intro x
    rcases bits x with h | h
    · exact ⟨0,(eval a).map_zero.trans h.symm⟩
    obtain ⟨v,hv⟩ := Reconstruccion.ev_hits_one a
    exact ⟨v,hv.trans h.symm⟩
  · intro x
    obtain ⟨v,h,k⟩ := (P d).onto x.1 x.2
    exact ⟨v,Prod.ext h k⟩

theorem complete (h : Reconstruccion.Reconstructs P) : Aridades.Complete (catalog P) := by
  intro f hf
  let g : Reconstruccion.Rule I D := {
    one := fun a => f _ (lamp P a)
    two := fun d => f _ (pair P d) }
  have n : Reconstruccion.Natural P g := {
    ss := fun a b u e => hf _ _ (lamp P a) (lamp P b) u e
    sd := fun a d u e => hf _ _ (lamp P a) (pair P d) u e
    ds := fun d a u e => hf _ _ (pair P d) (lamp P a) u e
    dd := fun d k u e => hf _ _ (pair P d) (pair P k) u e }
  obtain ⟨v,eq,_⟩ := h g n
  refine ⟨v,fun T t x => ?_⟩
  rcases t with ⟨a,rfl⟩ | ⟨d,rfl⟩
  · exact congrArg (fun m : Reconstruccion.Rule I D => m.one a x) eq.symm
  · exact congrArg (fun m : Reconstruccion.Rule I D => m.two d x) eq.symm

theorem panel (h : Reconstruccion.Reconstructs P) : Panel (catalog P) :=
  ⟨complete P h,transitive P,on_units P,on_pairs P⟩

theorem design : Panel (catalog (Reconstruccion.design (I := I))) :=
  panel _ Reconstruccion.upper_bound

theorem linked [Nontrivial I] [Fintype I] [Fintype J] (a : Reconstruccion.L I) :
    let Q := Reconstruccion.design (I := I)
    Fintype.card (Reconstruccion.Large I) = 2^Fintype.card I - 1 - Fintype.card I ∧
    ∀ (F : Family (catalog Q) J) (G : Op J (Fin 3 × B)),
      Extension F (eval a) G ↔
      ∃ (j : J) (v : V I),
        (∀ T t (x : J → T.X), F T t x = step T v (x j)) ∧
        ∀ x, G x = move (eval a) v (x j) := by
  intro Q
  have pal : Colors (Fin 3) := ⟨0,1,2,by decide,by decide,by decide⟩
  exact ⟨Reconstruccion.upper_card_any _,fun _ G => three_copies design (lamp Q a) pal G⟩

/-- A sequent in the signature with one operation for each composite switch. For finite I the disjunction
over the nonzero v is finite. -/
def FixedSomewhere {X : Type} (m : V I → X → X) : Prop :=
  ∀ x, ∃ v, v ≠ 0 ∧ m v x = x

theorem small_action {X : Type} [Fintype I] [Fintype X] (m : V I → X → X)
    (zero : ∀ x, m 0 x = x) (law : ∀ v w x, m v (m w x) = m (v+w) x)
    (small : Fintype.card X < 2 ^ Fintype.card I) : FixedSomewhere m := by
  intro x
  have hist : ¬ Injective (fun v => m v x) := by
    intro inj
    have le := Fintype.card_le_of_injective _ inj
    simp only [V,B,Fintype.card_fun,ZMod.card] at le
    exact (not_le_of_gt small) le
  obtain ⟨v,w,eq,ne⟩ := Function.not_injective_iff.mp hist
  refine ⟨-w+v,?_,?_⟩
  · intro hn
    exact ne (neg_add_eq_zero.mp hn).symm
  · change m v x = m w x at eq
    rw [← law,eq,law,neg_add_cancel,zero]

theorem regular_fails [Fintype I] :
    Fintype.card (V I) = 2 ^ Fintype.card I ∧
    ¬ FixedSomewhere (I := I) (fun v x : V I => x + v) := by
  constructor
  · simp [V,B,ZMod.card]
  · intro h
    obtain ⟨v,d,e⟩ := h 0
    exact d (by simpa using e)

theorem catalog_obeys [Fintype I] (three : 3 ≤ Fintype.card I) :
    ∀ T, catalog P T → FixedSomewhere (step T) := by
  intro T t
  have big : 8 ≤ 2 ^ Fintype.card I :=
    Nat.pow_le_pow_right (by decide : 2 > 0) three
  have small : ∃ f : Fintype T.X, @Fintype.card T.X f < 2 ^ Fintype.card I := by
    rcases t with ⟨a,rfl⟩ | ⟨d,rfl⟩
    · change ∃ f : Fintype B, @Fintype.card B f < _
      exact ⟨inferInstance, by simp only [B,ZMod.card]; omega⟩
    · change ∃ f : Fintype (B × B), @Fintype.card (B × B) f < _
      exact ⟨inferInstance, by simp only [B,Fintype.card_prod,ZMod.card]; omega⟩
  obtain ⟨f,less⟩ := small
  exact small_action (step T) (by simp [step]) (by
    intro v w x
    simp only [step,map_add]
    abel) less

theorem copies_obey [Fintype I] (three : 3 ≤ Fintype.card I) (a : V I →+ B) :
    FixedSomewhere (move (K := Fin 3) a) := by
  have big : 8 ≤ 2 ^ Fintype.card I :=
    Nat.pow_le_pow_right (by decide : 2 > 0) three
  apply small_action
  · intro x
    simp [move]
  · intro v w x
    simp only [move,map_add]
    exact Prod.ext rfl (by dsimp; abel)
  · simp only [B,Fintype.card_prod,ZMod.card,Fintype.card_fin]
    omega

/-- One family of objects settles every finite arity and satisfies a sequent that is false in the regular
action. Refuting that sequent needs an example with at least 2^r states. -/
theorem operations_not_laws [Fintype I] (three : 3 ≤ Fintype.card I)
    (a : Reconstruccion.L I) :
    let Q := Reconstruccion.design (I := I)
    (∀ (K : Type) [Fintype K] (F : Family (catalog Q) K) (G : Op K (Fin 3 × B)),
      Extension F (eval a) G ↔
      ∃ (j : K) (v : V I), (∀ T t (x : K → T.X), F T t x = step T v (x j)) ∧
        ∀ x, G x = move (eval a) v (x j)) ∧
    (∀ T, catalog Q T → FixedSomewhere (step T)) ∧
    FixedSomewhere (move (K := Fin 3) (eval a)) ∧
    ¬ FixedSomewhere (I := I) (fun v x : V I => x + v) ∧
    (∀ (X : Type) [Fintype X] (m : V I → X → X),
      (∀ x, m 0 x = x) → (∀ v w x, m v (m w x) = m (v+w) x) →
      ¬ FixedSomewhere m → 2 ^ Fintype.card I ≤ Fintype.card X) := by
  intro Q
  have nt : Nontrivial I := ⟨Fintype.one_lt_card_iff.mp (by omega)⟩
  exact ⟨fun _ _ => (linked a).2,catalog_obeys Q three,copies_obey three (eval a),
    regular_fails.2, fun _ _ m z h bad => le_of_not_gt (fun less => bad (small_action m z h less))⟩

end PanelMinimo
