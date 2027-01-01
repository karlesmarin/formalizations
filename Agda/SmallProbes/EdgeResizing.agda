{-# OPTIONS --safe --without-K #-}

--| IDEA   resize only the squashed comparisons between codes: the edge "p names a type below a type
--|        named by q" lives in U+, and asking each such edge to have a small logical copy is enough
--|        for the diagonal over all small types.
--| SCOPE  funext for sections over subtypes of A (SubFE A), small truncations at U and U+, and
--|        small copies of the edges under NOT-NOT; no assumption that Omega is small.
--| OPEN   whether the edges can be shown small without resizing.
--| The trees and the diagonal are those of
--| Probes.agda (Trees, Trees.Argument), with every small type as a candidate; this file only
--| supplies the naming relation, the resized edges and the rank.
module EdgeResizing where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base
open import Probes using (module Trees)
open import Coverage using (Squashing; Mere; mere-to-dense)

--| Resizing for propositions one level up; maps each way suffice.
Resize : (u : Level) → Set (lsuc (lsuc u))
Resize u = (P : Ω (lsuc u)) → Σ (Ω u) (λ Q → (fst P → fst Q) × (fst Q → fst P))

module Edges {u : Level} (s : Squashing u) (t : Squashing (lsuc u))
             (A : Set u) (d : A → Pred u) where
  open Squashing s
  open Trees A

  --| The profile of Y, with a real (small) truncation.
  profile : Set u → Pred u
  profile Y X = sq (D X Y) , prop _

  --| "p names Y" (a large type: it quantifies over all small X).
  L : A → Set u → Set (lsuc u)
  L p Y = Agree (profile Y) (d p)

  Big : A → A → Set (lsuc u)
  Big p q = Σ (Set u) (λ X → L p X × fst (d q X))

  --| The edge between codes, a proposition of U+.
  Edge : A → A → Ω (lsuc u)
  Edge p q = Squashing.sq t (Big p q) , Squashing.prop t _

  --| THE HYPOTHESIS: every edge has a small logical copy, chosen for all p, q at once.
  SmallEdges : Set (lsuc u)
  SmallEdges = (p q : A) → Σ (Ω u)
    (λ Q → (fst (Edge p q) → fst Q) × (fst Q → fst (Edge p q)))

  data Raise (C : Set u) : Set (lsuc u) where
    raise : C → Raise C

  un : {C : Set u} → Raise C → C
  un (raise x) = x

  prop-raise : {C : Set u} → Prop₀ C → Prop₀ (Raise C)
  prop-raise h (raise x) (raise y) = ap raise (h x y)

  module Argument' (fe : SubFE A) (m : SmallEdges) where
    R : A → A → Set u
    R p q = fst (fst (m p q))

    R-prop : (p q : A) → Prop₀ (R p q)
    R-prop p q = snd (fst (m p q))

    --| A named type below a named type gives an edge.
    edge : (X : Set u) {Y : Set u} {p q : A}
         → L p X → L q Y → D X Y → R p q
    edge X {p = p} {q} h g b = fst (snd (m p q))
      (Squashing.point t (X , h , fst (g X) (point b)))

    --| An edge is eliminated into any small proposition.
    cases : (p q : A) (Y : Set u) → L q Y → {C : Set u} → Prop₀ C
          → ((X : Set u) → L p X → D X Y → C) → R p q → C
    cases p q Y g h k r = un (Squashing.out t (prop-raise h)
      (λ { (X , l , z) → raise (out h (k X l) (snd (g X) z)) }) (snd (snd (m p q)) r))

    --| Accessibility for R, and the rank of a tree as a type (Probes.Trees.Access).
    open Access fe R R-prop

    --| The diagonal of Probes.agda with every small type as a candidate and L as naming.
    module Diag (dense : Dense d) = Argument fe R R-prop L (Set u) (λ X → X)
      (λ Y → dense (profile Y)) (λ p q X h g b → edge X h g b)
      (λ q Y g p k r → cases p q Y g (acc-prop p) k r) rank rank-lower

  --| THEOREM: if every edge NOT-NOT has a small copy, a NOT-NOT surjective decoder is impossible.
  obstruction : SubFE A → Dense d → NotNot SmallEdges → Empty
  obstruction fe dense nn = nn (λ m → Argument'.Diag.contradiction fe m dense)

  by-resizing : SubFE A → Resize u → Dense d → Empty
  by-resizing fe resize dense = obstruction fe dense
    (λ k → k (λ p q → resize (Edge p q)))

  --| COROLLARY: with resizing at U+, a mere cover is impossible.
  no-mere : SubFE A → Resize u → Mere t d → Empty
  no-mere fe resize h = by-resizing fe resize (mere-to-dense t {d = d} h)
