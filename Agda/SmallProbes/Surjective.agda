{-# OPTIONS --safe --without-K #-}

--| IDEA   labels need not be chosen: take every code of A as a label and let "a names Y" be a relation.
--|        Collisions and missing choices are harmless, because every goal is a proposition or Empty.
--| SCOPE  small dependent funext, a small propositional quantifier over U (a fragment of resizing), and a
--|        decoder d : A -> (U -> Omega) that is only NOT-NOT surjective up to logical equivalence.
--|        No splitting, no sethood of A, no propext, no replacement, no quotients, no truncation assumed.
--| OPEN   can the small quantifier be removed?
--| Since 31-dec this file only supplies the naming relation and the edges; the trees and the
--| diagonal are those of Probes.agda (Trees, Trees.Argument), with every small type as a
--| candidate.
module Surjective where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base
open import Probes using (module Trees)

--| A small stand-in for "for every small type", for small propositions.
record SmallForall (u : Level) : Set (lsuc u) where
  field
    All : (Set u → Ω u) → Set u
    all-prop : (F : Set u → Ω u) → Prop₀ (All F)
    intro-all : (F : Set u → Ω u) → ((X : Set u) → fst (F X)) → All F
    use-all : (F : Set u → Ω u) → All F → (X : Set u) → fst (F X)

module Proof {u : Level} (fe : SmallFE u) (Q : SmallForall u) where
  open SmallForall Q

  --| Truncation and existence come free from the quantifier.
  SqBody : Set u → Set u → Ω u
  SqBody T X = ((h : Prop₀ X) → (T → X) → X) , (λ f g → fe (λ h → pi-prop fe (λ _ → h) (f h) (g h)))

  --| "T is inhabited": every small proposition implied by T holds.
  Squash : Set u → Set u
  Squash T = All (SqBody T)

  unit : {T : Set u} → T → Squash T
  unit {T} t = intro-all (SqBody T) (λ X _ k → k t)

  elim : {T P : Set u} → Prop₀ P → (T → P) → Squash T → P
  elim {T} {P} h f s = use-all (SqBody T) s P h f

  Imp : (F : Set u → Set u) (C : Set u) → Prop₀ C → Set u → Ω u
  Imp F C h T = (F T → C) , pi-prop fe (λ _ → h)

  ExBody : (Set u → Set u) → Set u → Ω u
  ExBody F C = ((h : Prop₀ C) → All (Imp F C h) → C) , (λ f g → fe (λ h → pi-prop fe (λ _ → h) (f h) (g h)))

  --| "There is a small type T with F T"; it eliminates into small propositions only.
  Ex : (Set u → Set u) → Set u
  Ex F = All (ExBody F)

  ex-prop : (F : Set u → Set u) → Prop₀ (Ex F)
  ex-prop F = all-prop (ExBody F)

  intro-ex : (F : Set u → Set u) (T : Set u) → F T → Ex F
  intro-ex F T x = intro-all (ExBody F) (λ C h k → use-all (Imp F C h) k T x)

  use-ex : (F : Set u → Set u) {P : Set u} → Prop₀ P → ((T : Set u) → F T → P) → Ex F → P
  use-ex F {P} h k t = use-all (ExBody F) t P h (intro-all (Imp F P h) k)

  --| MAIN THEOREM (Surjective.contradiction): no small A covers the predicates, even without choosing codes.
  module Surjective (A : Set u) (dec : A → Pred u)
    (surj : (F : Pred u)
          → (Σ A (λ a → (X : Set u) → (fst (dec a X) → fst (F X)) × (fst (F X) → fst (dec a X))) → Empty)
          → Empty) where

    open Trees A

    profile : Set u → Pred u
    profile Y X = Squash (D X Y) , all-prop (SqBody (D X Y))

    --| "a names Y": the code a decodes to the profile of Y, up to logical equivalence.
    Same : A → Set u → Set u → Ω u
    Same a Y X = ((fst (dec a X) → fst (profile Y X)) × (fst (profile Y X) → fst (dec a X)))
               , sigma-prop (pi-prop fe (λ _ → snd (profile Y X))) (λ _ → pi-prop fe (λ _ → snd (dec a X)))

    Names : A → Set u → Set u
    Names a Y = All (Same a Y)

    --| Every type has, NOT-NOT, some name in A. Several codes may name the same type.
    cover : (Y : Set u) → (Σ A (λ a → Names a Y) → Empty) → Empty
    cover Y no = surj (profile Y) (λ { (a , h) → no (a , intro-all (Same a Y) h) })

    witness : A → A → Set u → Set u
    witness p q X = Names p X × fst (dec q X)

    --| The order on codes: p names some type that sits below a type named by q.
    R : A → A → Set u
    R p q = Ex (witness p q)

    edge : {X Y : Set u} (p q : A) → Names p X → Names q Y → D X Y → R p q
    edge {X} {Y} p q np nq d =
      intro-ex (witness p q) X (np , snd (use-all (Same q Y) nq X) (unit d))

    cases : (q : A) (Y : Set u) → Names q Y → (p : A) {C : Set u} → Prop₀ C
          → ((X : Set u) → Names p X → D X Y → C) → R p q → C
    cases q Y nq p h k = use-ex (witness p q) h
      (λ X w → elim h (k X (fst w)) (fst (use-all (Same q Y) nq X) (snd w)))

    --| Accessibility for R, and the rank of a tree as a type (Probes.Trees.Access).
    open Access (all-to-sub fe A) R (λ p q → ex-prop (witness p q))

    --| The diagonal of Probes.agda with every small type as a candidate.
    open Argument (all-to-sub fe A) R (λ p q → ex-prop (witness p q)) Names (Set u) (λ X → X)
      cover (λ p q X np nq d → edge p q np nq d)
      (λ q Y nq p k r → cases q Y nq p (acc-prop p) k r) rank rank-lower public
