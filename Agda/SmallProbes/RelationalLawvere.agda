{-# OPTIONS --safe --without-K #-}

-- Relational Lawvere without a reader (paper, Proposition 22, label prop:noreader).
-- Idea: on I = Sigma q, Acc q the relation "the root of i accepts the rank of j" is irreflexive (no-descent), and for
--   every g : I -> I the sum of the grown ranks of g yields a row s(g) with s(g) ~ g j; r(i, j) = i is a projection.
-- Scope: Bounds.first (labels + chosen names, first generalization), Bounds.second (Cover + labels, double-negation
--   variant), via-first (Theorem 1 exactly). Uses read, accessible and no-descent of Diagonal, not its contradiction.
-- Open: nothing beyond the paper's questions; with g = id the argument is the diagonal of Probes.agda.
-- The relation is acceptance of a rank, not logical equivalence on propositions.
module RelationalLawvere where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Sigma
open import Base
open import Probes using (module Proof; module Trees)
open import Lawvere using (Iff; module First; module Second)

module Bounds {u : Level} (fe : SmallFE u)
              (A : Set u) (dec : A → Pred u) (B : Set u) (El : B → Ω u) where

  open Proof fe A dec B El
  open Trees A using (D; grow; tagged)

  Named : Set u → Set u
  Named Y = Σ A (λ q → Names q Y)

  Chosen : Set (lsuc u)
  Chosen = (Y : Set u) → Named Y

  Labels : (A → A → B) → Set u
  Labels m = (p q : A) → Iff (E (m p q)) (M p q)

  module Fixed (cover : Cover) (m : A → A → B) (code : Labels m) where

    open At m using (Acc; acc-prop)
    open Diagonal cover m code using (read; accessible; no-descent)

    I : Set u
    I = Σ A Acc

    probe : I → Probe
    probe i = read (fst (snd i))

    rank : I → Set u
    rank i = H (probe i)

    infix 4 _≈_
    _≈_ : I → I → Set u
    i ≈ j = fst (dec (fst i) (rank j))

    -- If the root accepts its own rank, any name of that rank gives
    -- precisely the edge excluded by no-descent.
    irreflexive : (i : I) → i ≈ i → Empty
    irreflexive (q , t , ht) a = cover (H (read t)) (λ { (p , np) →
      no-descent t q ht p np
        (snd (code p q) (unit {T = witness p q} (read t , np , a))) })

    -- The family indexed by g is bounded by the sum of its grown ranks.
    total-for : (I → I) → Set u
    total-for g = Σ A (λ p → Σ (Acc p) (λ a → grow (rank (g (p , a)))))

    inside-for : (g : I → I) (j : I) → D (rank (g j)) (total-for g)
    inside-for g (p , a) = tagged {C = Acc} acc-prop
      (λ q b → rank (g (q , b))) p a

    r : I → I → I
    r i j = i

    Row : (I → I) → Set u
    Row g = Σ I (λ i → (j : I) → r i j ≈ g j)

    row : (g : I → I) → Named (total-for g) → Row g
    row g (q , nq) = (q , accessible (total-for g) q nq) ,
      (λ j → snd (nq (probe (g j)))
        (unit {T = D (rank (g j)) (total-for g)} (inside-for g j)))

    no-fixed-id : Σ I (λ i → i ≈ i) → Empty
    no-fixed-id (i , ai) = irreflexive i ai

    -- The first theorem uses actual choices of profile names.
    use-first : Chosen → Empty
    use-first choose-name =
      no-fixed-id (First.relational-LFPT I I _≈_ r s rs (λ i → i))
      where
      chosen-row : (g : I → I) → Row g
      chosen-row g = row g (choose-name (total-for g))

      s : (I → I) → I
      s g = fst (chosen-row g)

      rs : (g : I → I) (j : I) → r (s g) j ≈ g j
      rs g = snd (chosen-row g)

    -- The second theorem here is the double-negation variant in Lawvere.
    use-second : Empty
    use-second =
      Second.relational-surjection-LFPT I I _≈_ r rows (λ i → i) no-fixed-id
      where
      rows : (g : I → I) → NotNot (Row g)
      rows g k = cover (total-for g) (λ n → k (row g n))

  first : (m : A → A → B) → Labels m → Chosen → Empty
  first m code names = Fixed.use-first (λ Y k → k (names Y)) m code names

  second : Cover → (m : A → A → B) → Labels m → Empty
  second = Fixed.use-second

-- Specialization to Theorem 1. The chosen encoder supplies both the
-- matrix labels and the actual names needed by the first generalization.
via-first : {u : Level} → SmallFE u → (A : Set u) (dec : A → Pred u) (enc : Pred u → A)
          → ((F : Pred u) (X : Set u) → Iff (fst (dec (enc F) X)) (fst (F X)))
          → Empty
via-first {u} fe A dec enc law = L.first m code names
  where
  el : A → Ω u
  el a = dec a One

  open Proof fe A dec A el
  module L = Bounds fe A dec A el

  predicate : A → A → Pred u
  predicate p q _ = M p q , M-prop p q

  m : A → A → A
  m p q = enc (predicate p q)

  code : L.Labels m
  code p q = law (predicate p q) One

  names : L.Chosen
  names Y = enc (profile Y) , (λ t → law (profile Y) (H t))
