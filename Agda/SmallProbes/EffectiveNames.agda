{-# OPTIONS --safe --without-K #-}

--| IDEA   a merely surjective decoder is impossible if the logical value of a code, a ↦ E a, has an
--|        effective quotient: a set B and q : A -> B with q a = q b exactly when E a and E b are
--|        logically equivalent. Then every small proposition gets a chosen code in B, without
--|        choosing a representative, and Coverage.obstruction applies.
--| SCOPE  small dependent funext, a truncation one level up (Squashing (lsuc u)), and the effective
--|        names, needed only under NOT-NOT. No quotient induction, propext or large funext.
--| OPEN   whether effective names exist (or can be avoided) in the base theory.
--| Built on Coverage.agda (probe diagonal). no-mere asks SmallFE, which gives SubFE A (Base.all-to-sub).
--|
module EffectiveNames where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base
open import Coverage

module Kernel {u : Level} (A : Set u) (d : A → Pred u) where

  --| The logical value of a code: its predicate at the unit type.
  E : A → Ω u
  E a = d a One

  _⇔_ : Ω u → Ω u → Set u
  P ⇔ Q = (fst P → fst Q) × (fst Q → fst P)

  --| Effective names for the logical value: a set B and a map q whose kernel is equivalence.
  record Names : Set (lsuc u) where
    field
      B : Set u
      bs : IsSet B
      q : A → B
      sound : (a b : A) → (E a ⇔ E b) → q a ≡ q b
      effective : (a b : A) → q a ≡ q b → E a ⇔ E b

  module Build (s : Squashing u) (t : Squashing (lsuc u))
               (h : Mere t d) (names : Names) where
    open Names names
    open Squashing s

    --| The value at a name: the squashed truth in its fiber.
    At : B → Set u
    At b = Σ A (λ a → (q a ≡ b) × fst (E a))

    D : B → Ω u
    D b = sq (At b) , prop _

    --| Recording the image point plus mere membership gives a proposition.
    Witness : Ω u → B → Set u
    Witness P b = Σ A (λ a → (q a ≡ b) × (P ⇔ E a))

    Name : Ω u → Set u
    Name P = Σ B (λ b → sq (Witness P b))

    same : (P : Ω u) (b b' : B) → Witness P b → Witness P b' → b ≡ b'
    same P b b' (a , e , f , g) (a' , e' , f' , g') =
      rev e ∙ sound a a' ((λ x → f' (g x)) , (λ x → f (g' x))) ∙ e'

    --| Each proposition has at most one name.
    unique : (P : Ω u) → Prop₀ (Name P)
    unique P (b , w) (b' , w') = pair-path {B = λ z → sq (Witness P z)}
      (out (bs b b') (λ v → out (bs b b') (same P b b' v) w') w)
      (prop _ _ _)

    --| ... and at least one: so the mere cover gives a chosen name.
    name : (P : Ω u) → Name P
    name P = lower (Squashing.out t (lifted (unique P))
      (λ { (a , l) → lift (q a , point (a , refl , l One)) }) (h (λ _ → P)))

    forward : (P : Ω u) (b : B) → sq (Witness P b) → fst P → fst (D b)
    forward P b w x = out (snd (D b))
      (λ { (a , e , f , g) → point (a , e , f x) }) w

    backward : (P : Ω u) (b : B) → sq (Witness P b) → fst (D b) → fst P
    backward P b w y = out (snd P)
      (λ { (a , e , f , g) → out (snd P)
        (λ { (a' , e' , v) → g (fst (effective a' a (e' ∙ rev e)) v) }) y }) w

    --| Chosen truth codes in B, without selecting a representative.
    truth : TruthCodes D
    truth = record
      { c = λ P → fst (name P)
      ; up = λ P → forward P (fst (name P)) (snd (name P))
      ; down = λ P → backward P (fst (name P)) (snd (name P)) }

    contradiction : SmallFE u → Empty
    contradiction fe = obstruction fe A d B D
      (mere-to-dense t {d = d} h) (codes-to-matrices {E = D} truth)

  --| THEOREM: with effective names (NOT-NOT), a mere cover is impossible.
  no-mere : SmallFE u → (t : Squashing (lsuc u)) → NotNot Names → Mere t d → Empty
  no-mere fe t nn h =
    nn (λ n → Build.contradiction (Church.from-mere fe A d t h) t h n fe)

  ordinary : SmallFE u → (t : Squashing (lsuc u)) → Names → Mere t d → Empty
  ordinary fe t n = no-mere fe t (λ k → k n)
