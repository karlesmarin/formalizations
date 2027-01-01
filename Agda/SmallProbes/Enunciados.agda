{-# OPTIONS --safe --without-K #-}

--| IDEA   one place where the final statements of the paper are written out in full, so that a
--|        change in any file that alters a statement fails here.
--| SCOPE  only restates types; every proof is the name of a theorem in another file.
--| OPEN   none.
module Enunciados where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base
open import Probes
open import Surjective using (SmallForall)
import Surjective
open import FromResizing
open import Coverage
open import EffectiveNames
open import LocalWISC
open import EdgeResizing
open import MoreStructures

--| §2. With small funext alone, no small A has a chosen logical name for every predicate.
§2-no-logical-copy : {u : Level} → SmallFE u → (A : Set u) (dec : A → Pred u) (enc : Pred u → A)
                   → ((F : Pred u) (X : Set u)
                      → (fst (dec (enc F) X) → fst (F X)) × (fst (F X) → fst (dec (enc F) X)))
                   → Empty
§2-no-logical-copy = no-logical-copy

--| §2. Corollary: no magma in U is isomorphic to the meet of predicates.
§2-no-small-magma : {u : Level} → SmallFE u
                  → (M : Set u) (_∙M_ : M → M → M) (c : Copy (Pred u) M)
                  → ((F G : Pred u) → Copy.enc c (meet F G) ≡ Copy.enc c F ∙M Copy.enc c G)
                  → Empty
§2-no-small-magma = no-small-magma

--| §3. The matrix M has no simultaneous labels in any small alphabet B.
§3-diagonal : {u : Level} (fe : SmallFE u) (A : Set u) (dec : A → Pred u) (B : Set u) (El : B → Ω u)
            → Proof.Cover fe A dec B El → (m : A → A → B)
            → ((p q : A) → (fst (El (m p q)) → Proof.M fe A dec B El p q)
                         × (Proof.M fe A dec B El p q → fst (El (m p q))))
            → Empty
§3-diagonal fe A dec B El = Proof.Diagonal.contradiction fe A dec B El

--| §5. The same, in matrix form: Dense plus all matrices realized is impossible.
§5-obstruction : {u : Level} → SmallFE u → (A : Set u) (d : A → Pred u) (B : Set u) (E : B → Ω u)
               → Dense d → Matrices A E → Empty
§5-obstruction = obstruction

--| §5. A small quantifier over U suffices for a merely (NOT-NOT) surjective decoder.
§5-small-forall : {u : Level} (fe : SmallFE u) (Q : SmallForall u) (A : Set u) (dec : A → Pred u)
                → ((F : Pred u)
                   → (Σ A (λ a → (X : Set u) → (fst (dec a X) → fst (F X)) × (fst (F X) → fst (dec a X)))
                      → Empty) → Empty)
                → Empty
§5-small-forall fe Q A dec surj = Surjective.Proof.Surjective.contradiction fe Q A dec surj

--| §5. Resizing gives that quantifier.
§5-from-resizing : {u : Level} → Resizing u → BigFE u → SmallFE u → (A : Set u) (dec : A → Pred u)
                 → ((F : Pred u)
                    → (Σ A (λ a → (X : Set u) → (fst (dec a X) → fst (F X)) × (fst (F X) → fst (dec a X)))
                       → Empty) → Empty)
                 → Empty
§5-from-resizing = no-cover

--| §5. Effective names for the logical value (NOT-NOT) rule out a mere cover.
§5-effective-names : {u : Level} (A : Set u) (d : A → Pred u) → SmallFE u → (t : Squashing (lsuc u))
                   → NotNot (Kernel.Names A d) → Mere t d → Empty
§5-effective-names = Kernel.no-mere

--| §5. Local WISC at A x A (NOT-NOT) rules out a mere cover.
§5-local-wisc : {u : Level} (s : Squashing u) (A : Set u) (d : A → Pred u) → SmallFE u
              → (t : Squashing (lsuc u)) → NotNot (Local.LocalWISC s A d) → Mere t d → Empty
§5-local-wisc = Local.by-wisc

--| §5. Small copies of the edges (NOT-NOT) rule out a NOT-NOT surjective decoder.
§5-resized-edges : {u : Level} (s : Squashing u) (t : Squashing (lsuc u)) (A : Set u) (d : A → Pred u)
                 → SubFE A → Dense d → NotNot (Edges.SmallEdges s t A d) → Empty
§5-resized-edges = Edges.obstruction
