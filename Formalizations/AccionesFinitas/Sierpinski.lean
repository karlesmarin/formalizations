/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Order.Heyting.Basic

/-!
# One chain connecting Jost p. 267 and Caramello pp. 75, 126 and 131

We determine when join with a preserves the Heyting implication and give a three-valued control. We then
model pairs of stable subsets of a function between sets, with classical external semantics, and certify
their implication and negation, De Morgan's law and the excluded-middle criterion. The equivalence of sites
and the general statements of topos theory are outside the scope.

## Main results

* `join_preserves_imp_iff`: the exact condition is a ⊔ aᶜ = ⊤.
* `three_tests`: the three-element chain separates the two formulas.
* `Piece.deMorgan`: the disjunction of negation and double negation covers for every arrow.
* `Piece.noEM`: there is a counterexample on the identity arrow of the singleton.
-/

@[expose] public section

namespace Sierpinski

/-- The upper interval inherits the implication. This is the equality in the ambient algebra saying that
    x ↦ a ⊔ x preserves that operation. -/
theorem join_preserves_imp_iff {L : Type*} [HeytingAlgebra L] (a : L) :
    (∀ x y : L, a ⊔ (x ⇨ y) = ((a ⊔ x) ⇨ (a ⊔ y))) ↔ a ⊔ aᶜ = ⊤ := by
  constructor
  · intro h
    have hh := h a ⊥
    rw [himp_bot, sup_idem, sup_bot_eq, himp_self] at hh
    exact hh
  · intro ha x y
    have hx : (a ⇨ (a ⊔ y)) = ⊤ := himp_eq_top_iff.mpr le_sup_left
    rw [sup_himp_distrib, hx, top_inf_eq]
    refine le_antisymm (sup_le (le_sup_left.trans le_himp)
      (himp_le_himp_left le_sup_right)) ?_
    let t := x ⇨ (a ⊔ y)
    have h : t ⊓ aᶜ ≤ (x ⇨ y) := by
      rw [le_himp_iff, inf_right_comm]
      have h' : (t ⊓ x) ⊓ aᶜ ≤ (a ⊔ y) ⊓ aᶜ :=
        inf_le_inf himp_inf_le le_rfl
      refine h'.trans ?_
      rw [inf_sup_right, inf_compl_eq_bot, bot_sup_eq]
      exact inf_le_left
    calc
      t = t ⊓ (a ⊔ aᶜ) := by rw [ha, inf_top_eq]
      _ = (t ⊓ a) ⊔ (t ⊓ aᶜ) := inf_sup_left _ _ _
      _ ≤ a ⊔ (x ⇨ y) := sup_le_sup inf_le_right h

/-- Table for the chain 0 < 1 < 2. The first part checks the adjunction separately from the negative test;
    the second includes the control from Jost. -/
def imp3 (x y : Fin 3) : Fin 3 := if x ≤ y then 2 else y

theorem three_tests :
    (∀ t x y : Fin 3, t ≤ imp3 x y ↔ min t x ≤ y) ∧
    (imp3 1 1 = 2 ∧ max (imp3 1 0) 1 = 1) ∧
    (max 1 (imp3 1 0) ≠ imp3 (max 1 1) (max 1 0)) ∧
    (∀ a : Fin 3, (∀ x y : Fin 3, max a (imp3 x y) = imp3 (max a x) (max a y))
      ↔ (a = 0 ∨ a = 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Subobject of the arrow f. Each component is a predicate and the square commutes in the sense that
    membership is preserved from one stage to the next. -/
structure Piece {X Y : Type*} (f : X → Y) where
  here : X → Prop
  there : Y → Prop
  stable : ∀ x, here x → there (f x)

namespace Piece

variable {X Y : Type*} {f : X → Y}

def below (P Q : Piece f) : Prop :=
  (∀ x, P.here x → Q.here x) ∧ (∀ y, P.there y → Q.there y)

def meet (P Q : Piece f) : Piece f where
  here x := P.here x ∧ Q.here x
  there y := P.there y ∧ Q.there y
  stable x h := ⟨P.stable x h.1, Q.stable x h.2⟩

def join (P Q : Piece f) : Piece f where
  here x := P.here x ∨ Q.here x
  there y := P.there y ∨ Q.there y
  stable x h := h.imp (P.stable x) (Q.stable x)

def implies (P Q : Piece f) : Piece f where
  here x := (P.here x → Q.here x) ∧ (P.there (f x) → Q.there (f x))
  there y := P.there y → Q.there y
  stable _ h := h.2

theorem residual (T P Q : Piece f) :
    below T (implies P Q) ↔ below (meet T P) Q := by
  constructor
  · intro h
    exact ⟨fun x hx => (h.1 x hx.1).1 hx.2, fun y hy => h.2 y hy.1 hy.2⟩
  · intro h
    exact ⟨fun x hx => ⟨fun hp => h.1 x ⟨hx, hp⟩,
      fun hp => h.2 (f x) ⟨T.stable x hx, hp⟩⟩, fun y hy hp => h.2 y ⟨hy, hp⟩⟩

def empty (f : X → Y) : Piece f where
  here _ := False
  there _ := False
  stable _ h := h

def neg (P : Piece f) : Piece f where
  here x := ¬ P.there (f x)
  there y := ¬ P.there y
  stable _ h := h

/-- The simplified formula for negation satisfies the universal property. -/
theorem negation (T P : Piece f) :
    below T P.neg ↔ below (meet T P) (empty f) := by
  constructor
  · intro h
    exact ⟨fun x hx => h.1 x hx.1 (P.stable x hx.2), fun y hy => h.2 y hy.1 hy.2⟩
  · intro h
    exact ⟨fun x hx hp => h.2 (f x) ⟨T.stable x hx, hp⟩,
      fun y hy hp => h.2 y ⟨hy, hp⟩⟩

def full (P : Piece f) : Prop := (∀ x, P.here x) ∧ (∀ y, P.there y)

/-- Excluded middle is used outside the category, for predicates on ordinary sets. No internal excluded
    middle is assumed. -/
theorem deMorgan (P : Piece f) : full (join P.neg P.neg.neg) :=
  ⟨fun x => Classical.em (¬ P.there (f x)), fun y => Classical.em (¬ P.there y)⟩

theorem excludedMiddle_iff (P : Piece f) :
    full (join P P.neg) ↔ ∀ x, P.there (f x) → P.here x := by
  constructor
  · intro h x hfx
    exact (h.1 x).resolve_right (fun k => k hfx)
  · intro h
    exact ⟨fun x => (Classical.em (P.there (f x))).imp (h x) id,
      fun y => Classical.em (P.there y)⟩

def later : Piece (id : Unit → Unit) where
  here _ := False
  there _ := True
  stable _ _ := True.intro

theorem noEM : ¬ full (join later later.neg) :=
  fun h => (excludedMiddle_iff later).mp h () True.intro

end Piece

end Sierpinski
