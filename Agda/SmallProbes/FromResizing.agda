{-# OPTIONS --safe --without-K #-}

--| IDEA   the small quantifier of Surjective.agda is an instance of propositional resizing.
--| SCOPE  resizing of propositions from U+ to U, plus funext from U into U+.
--| OPEN   none here; the hypothesis-free merely surjective case is open (see Probes.agda).
module FromResizing where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base using (Empty; _×_; Prop₀; Ω; Pred; SmallFE)
open import Surjective

--| Every proposition of U+ is equivalent to one of U.
Resizing : (u : Level) → Set (lsuc (lsuc u))
Resizing u = (P : Set (lsuc u)) → Prop₀ P → Σ (Ω u) (λ Q → (P → fst Q) × (fst Q → P))

--| Funext for functions from U+ into U (to show that "for all X, F X" is a proposition).
BigFE : (u : Level) → Set (lsuc (lsuc u))
BigFE u = {A : Set (lsuc u)} {B : A → Set u} {f g : (a : A) → B a} → ((a : A) → f a ≡ g a) → f ≡ g

module _ {u : Level} (resize : Resizing u) (big : BigFE u) where

  all-is-prop : (F : Pred u) → Prop₀ ((X : Set u) → fst (F X))
  all-is-prop F f g = big-fe (λ X → snd (F X) (f X) (g X))
    where
    big-fe : {f g : (X : Set u) → fst (F X)} → ((X : Set u) → f X ≡ g X) → f ≡ g
    big-fe = big

  --| The small quantifier of Surjective.agda: the resized "for all X, F X".
  quantifier : SmallForall u
  quantifier = record
    { All = λ F → fst (R F)
    ; all-prop = λ F → snd (R F)
    ; intro-all = λ F → fst (snd (resize _ (all-is-prop F)))
    ; use-all = λ F → snd (snd (resize _ (all-is-prop F)))
    }
    where
    R : Pred u → Ω u
    R F = fst (resize _ (all-is-prop F))

  --| COROLLARY: under resizing no small type covers the predicates, even without choosing codes.
  no-cover : SmallFE u → (A : Set u) (dec : A → Pred u)
           → ((F : Pred u)
              → (Σ A (λ a → (X : Set u) → (fst (dec a X) → fst (F X)) × (fst (F X) → fst (dec a X))) → Empty)
              → Empty)
           → Empty
  no-cover fe A dec surj = Proof.Surjective.contradiction fe quantifier A dec surj
