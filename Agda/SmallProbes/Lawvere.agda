{-# OPTIONS --safe --without-K #-}

--| IDEA   Escardo's two relational generalizations of Lawvere's fixed point theorem
--|        (TypeTopology, Various.LawvereFPT-Generalized, June 2026), rewritten in our base, and the
--|        exact place where they meet no-logical-copy.
--| SCOPE  plain MLTT plus small funext (only to make a negation a proposition). No truncation in
--|        our base: the second generalization is stated with NOT-NOT in place of the existential.
--|        Lawvere needs predicates on ONE index type I. Our decoder gives predicates on the
--|        universe, indexed by A. The bridge is a READER (T, ext): small types T b on which a
--|        predicate on A can be read back. With a reader, both generalizations give the result
--|        (via-reader-first, via-reader-second); without it they do not apply as stated.
--| OPEN   is there a reader for a covered A that is not built from the probe diagonal itself?
--|        via-reader-second needs no codes and no small quantifier: a reader built from Dense
--|        and SmallFE alone would answer the OPEN question of Probes.agda.
module Lawvere where

open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base

--| Logical equivalence.
Iff : {i j : Level} → Set i → Set j → Set (i ⊔ j)
Iff P Q = (P → Q) × (Q → P)

--| THE FIRST GENERALIZATION (Escardo, lines 116-127 at commit d08a6ed388): any relation in place of the identity
--| type; the proof is his, with _≈_ for _＝_.
module First {i j k : Level} (I : Set i) (X : Set j) (_≈_ : X → X → Set k)
  (r : I → I → X) (s : (I → X) → I)
  (rs : (g : I → X) (a : I) → r (s g) a ≈ g a) where

  lfix : (X → X) → X
  lfix f = r (s (λ a → f (r a a))) (s (λ a → f (r a a)))

  relational-LFPT : (f : X → X) → Σ X (λ x → x ≈ f x)
  relational-LFPT f = lfix f , rs (λ a → f (r a a)) (s (λ a → f (r a a)))

--| THE SECOND GENERALIZATION (Escardo, lines 198-208 at commit d08a6ed388), with NOT-NOT for the truncation.
module Second {i j k : Level} (I : Set i) (X : Set j) (_≈_ : X → X → Set k)
  (φ : I → I → X)
  (s : (g : I → X) → NotNot (Σ I (λ a → (b : I) → φ a b ≈ g b))) where

  relational-surjection-LFPT : (f : X → X) → NotNot (Σ X (λ x → x ≈ f x))
  relational-surjection-LFPT f no = s (λ a → f (φ a a)) (λ { (a , q) → no (φ a a , q a) })

--| Negation inside Omega u (small funext makes it a proposition).
data Void {u : Level} : Set u where

void-elim : {u j : Level} {Z : Set j} → Void {u} → Z
void-elim ()

neg : {u : Level} → SmallFE u → Ω u → Ω u
neg {u} fe P = (fst P → Void {u}) , (λ f g → fe (λ x → void-elim {u} (f x)))

_≈Ω_ : {u : Level} → Ω u → Ω u → Set u
P ≈Ω Q = Iff (fst P) (fst Q)

--| A fixed point of negation up to logical equivalence is absurd: no propext needed.
no-neg-fixed : {u : Level} (fe : SmallFE u) → Σ (Ω u) (λ P → P ≈Ω neg fe P) → Empty
no-neg-fixed {u} fe (P , e) = void-elim {u} (n (snd e n))
  where
  n : fst P → Void {u}
  n p = fst e p p

--| Cantor from the first generalization with ≈ = ↔: no type has an ↔-section of its predicates.
no-iff-section : {i u : Level} → SmallFE u → (I : Set i) (r : I → I → Ω u) (s : (I → Ω u) → I)
               → ((g : I → Ω u) (a : I) → r (s g) a ≈Ω g a) → Empty
no-iff-section fe I r s rs = no-neg-fixed fe (First.relational-LFPT I _ _≈Ω_ r s rs (neg fe))

--| Cantor from the second generalization: no type is NOT-NOT ↔-surjective onto its predicates.
no-iff-dense : {i u : Level} → SmallFE u → (I : Set i) (φ : I → I → Ω u)
             → ((g : I → Ω u) → NotNot (Σ I (λ a → (b : I) → φ a b ≈Ω g b))) → Empty
no-iff-dense fe I φ s = Second.relational-surjection-LFPT I _ _≈Ω_ φ s (neg fe) (no-neg-fixed fe)

--| THE MISSING PIECE: small types T b on which every predicate g on A is read back, up to ↔.
--| It is the predicate analogue of the datum R (S X) ≃ X of Escardo's Lemma₂.
record Reader {u : Level} (A : Set u) : Set (lsuc u) where
  field
    T : A → Set u
    ext : (A → Ω u) → Pred u
    ext-law : (g : A → Ω u) (b : A) → Iff (fst (ext g (T b))) (fst (g b))

--| With a reader, no-logical-copy is an instance of the FIRST generalization (≈ = ↔).
via-reader-first : {u : Level} → SmallFE u → (A : Set u) (dec : A → Pred u) (enc : Pred u → A)
                 → ((F : Pred u) (X : Set u)
                    → (fst (dec (enc F) X) → fst (F X)) × (fst (F X) → fst (dec (enc F) X)))
                 → Reader A → Empty
via-reader-first fe A dec enc law rd =
  no-iff-section fe A (λ a b → dec a (T b)) (λ g → enc (ext g))
    (λ g b → (λ x → fst (ext-law g b) (fst (law (ext g) (T b)) x))
           , (λ y → snd (law (ext g) (T b)) (snd (ext-law g b) y)))
  where open Reader rd

--| With a reader, a NOT-NOT surjective decoder (Dense) is impossible by the SECOND generalization;
--| no codes for the matrix and no small quantifier are needed.
via-reader-second : {u : Level} → SmallFE u → (A : Set u) (d : A → Pred u)
                  → Reader A → Dense d → Empty
via-reader-second fe A d rd dn =
  no-iff-dense fe A (λ a b → d a (T b))
    (λ g no → dn (ext g) (λ { (a , ag) → no (a , λ b →
        (λ x → fst (ext-law g b) (snd (ag (T b)) x))
      , (λ y → fst (ag (T b)) (snd (ext-law g b) y))) }))
  where open Reader rd
