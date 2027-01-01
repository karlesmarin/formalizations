{-# OPTIONS --safe --without-K #-}

--| IDEA   link two known facts with the no-copy theorem inside one checked development: the predicates
--|        on the universe form a set of the next universe with no copy in this one.
--| SCOPE  REPROOFS of what is in TypeTopology (repeated only because these files import builtins alone):
--|        omega-retract is an instance of codomain-is-retract-of-function-space-with-pointed-domain
--|        (UF.Retracts-FunExt); omega-is-set is Ω-is-set (UF.SubtypeClassifier-Properties); pred-is-set is
--|        the-powerset-of-the-universe-is-a-set (Ordinals.BuraliForti). Only the combination with no-copy,
--|        pred-set-no-copy, is not taken from there.
--| OPEN   not proved here: that Omega itself has a copy (two inverse laws) when the predicates have one.
module PredSet where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base
open import ProbeConsequences using (no-copy)

--| The constant predicate, and evaluation at the unit type.
const-pred : {u : Level} → Ω u → Pred u
const-pred P _ = P

ev-one : {u : Level} → Pred u → Ω u
ev-one F = F One

omega-retract : {u : Level} (P : Ω u) → ev-one (const-pred P) ≡ P
omega-retract P = refl

--| A copy of the predicates exhibits Omega as a retract of a type of the universe.
omega-retract-small : {u : Level} → Small u (Pred u)
                    → Σ (Set u) (λ A → Σ (Ω u → A) (λ s → Σ (A → Ω u) (λ r → (P : Ω u) → r (s P) ≡ P)))
omega-retract-small (A , c) =
    A
  , (λ P → Copy.enc c (const-pred P))
  , (λ a → ev-one (Copy.dec c a))
  , (λ P → ap ev-one (Copy.read-write c (const-pred P)))

module _ {u : Level} (fe : SmallFE u) (fe⁺ : SmallFE (lsuc u)) (pe : PropExt u) where

  --| Hedberg: a path of propositions is rebuilt from the two implications it induces.
  omega-is-set : IsSet (Ω u)
  omega-is-set = hedberg (λ P Q p → build (fwd p) (bwd p)) constant
    where
    fwd : {P Q : Ω u} → P ≡ Q → fst P → fst Q
    fwd p = tr (λ R → fst R) p

    bwd : {P Q : Ω u} → P ≡ Q → fst Q → fst P
    bwd p = tr (λ R → fst R) (rev p)

    build : {P Q : Ω u} → (fst P → fst Q) → (fst Q → fst P) → P ≡ Q
    build {P} {Q} f g = sub-path (prop-prop fe) (pe (snd P) (snd Q) f g)

    constant : (P Q : Ω u) (p q : P ≡ Q) → build (fwd p) (bwd p) ≡ build (fwd q) (bwd q)
    constant P Q p q =
        ap (λ f → build f (bwd p)) (pi-prop fe (λ _ → snd Q) (fwd p) (fwd q))
      ∙ ap (λ g → build (fwd q) g) (pi-prop fe (λ _ → snd P) (bwd p) (bwd q))

  --| Hedberg again: a path of predicates is rebuilt from its pointwise paths.
  pred-is-set : IsSet (Pred u)
  pred-is-set = hedberg (λ F G p → fe⁺ (at p))
    (λ F G p q → ap (λ h → fe⁺ h) (pi-prop fe⁺ (λ X → omega-is-set (F X) (G X)) (at p) (at q)))
    where
    at : {F G : Pred u} → F ≡ G → (X : Set u) → F X ≡ G X
    at p X = ap (λ H → H X) p

  --| A set of the next universe with no copy in this one.
  pred-set-no-copy : IsSet (Pred u) × (Small u (Pred u) → Empty)
  pred-set-no-copy = pred-is-set , no-copy fe
