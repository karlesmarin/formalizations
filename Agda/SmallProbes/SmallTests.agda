{-# OPTIONS --safe --without-K #-}

-- Two small families (paper, Theorem 2, label thm:families).
-- Idea: take as probes all pairs (m, t) with t : Raw m; then the rows (matrix constants, probe profiles, the profile
--   of total m for every m) and the columns (One and the probe types) are small types fixed before any code is chosen.
-- Scope: Tests.impossible: no c : Row -> A is correct on all (row, column) pairs; chosen-impossible gives Theorem 1 (thm:main).
-- Open: unifying these probes with those of Probes.agda under one diagonal (this module repeats part of Trees.Argument).
-- The resulting Names and matrix need not coincide with those of Probes.agda.
module SmallTests where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base
open import Probes using (module Trees; module Proof)
open import Lawvere using (Iff)

module Tests {u : Level} (fe : SmallFE u) (A : Set u) (d : A → Pred u) where

  open Trees A
  open Proof fe A d A (λ a → d a One)
    using (E; E-prop; Rel; module At; Squash; squash-prop; unit; profile; Same)

  Matrix : Set u
  Matrix = A → A → A

  Test : Set u
  Test = Σ Matrix (λ m → At.Raw m)

  H : Test → Set u
  H (m , t) = At.rank m t

  Names : A → Set u → Set u
  Names a Y = (t : Test) → Same a Y (H t)

  witness : A → A → Set u
  witness p q = Σ Test (λ t → Names p (H t) × fst (d q (H t)))

  M : A → A → Set u
  M p q = Squash (witness p q)

  -- total m is defined for every m, before giving any codes.
  total : Matrix → Set u
  total m = Σ A (λ p → Σ (At.Acc m p) (λ a → grow (At.rank m (fst a))))

  -- Both index types are small. Repeated rows need not have the same code.
  data Row : Set u where
    constant : A → A → Row
    local-profile : Test → Row
    sum-profile : Matrix → Row

  data Column : Set u where
    one : Column
    probe : Test → Column

  F : Row → Pred u
  F (constant p q) = λ _ → M p q , squash-prop (witness p q)
  F (local-profile t) = profile (H t)
  F (sum-profile m) = profile (total m)

  X : Column → Set u
  X one = One
  X (probe t) = H t

  FitsRow : Row → A → Set u
  FitsRow i a = (j : Column) → Iff (fst (d a (X j))) (fst (F i (X j)))

  OnTests : Set u
  OnTests = (t : Test) → NotNot (Σ A (λ p → Names p (H t)))

  -- Specialization of Trees.Argument. The hypothesis on all Y is
  -- replaced by just the names on tests, plus a name of total m.
  module Local (m : Matrix) (code : (p q : A) → Iff (E (m p q)) (M p q)) where
    open At m

    inside : (p : A) (a : Acc p) → D (rank (fst a)) (total m)
    inside = tagged acc-prop (λ _ a → rank (fst a))

    edge : {Y : Set u} (p q : A) (t : Test) → Names p (H t) → Names q Y
         → D (H t) Y → Rel m p q
    edge p q t np nq b = snd (code p q) (unit (t , np , snd (nq t) (unit b)))

    Goal : {Z : Set u} → V Z → Set (lsuc u)
    Goal {Z} t = (Y : Set u) (f : V Y → V Z)
               → Pres f → ((w : V Y) → f w ◁ t) → (q : A) → Names q Y → Acc q

    step : {Z : Set u} (t : V Z) → ((s : V Z) → s ◁ t → Goal s) → Goal t
    step t ih Y f pr bd q nq = acc {q = q} (λ z → descend (fst z) (snd z))
      where
      go : (p : A) (c : Test) → Names p (H c) → D (H c) Y → Acc p
      go p c np (e , i) =
        ih (f (bound i (lift e))) (bd (bound i (lift e))) (H c) (λ a → f (lift e a))
          (λ r → pr (lift-pres e r)) (λ a → pr (below i (lift e) a)) p np

      descend : (p : A) → Rel m p q → Acc p
      descend p r = fst (code p q) r m p
        (λ { (t' , np , dq) → fst (nq t') dq m p (go p t' np) })

    accessible : (Y : Set u) (q : A) → Names q Y → Acc q
    accessible Y =
      Desc.ind Goal step (bound i₀ (lift e)) Y (lift e) (lift-pres e) (below i₀ (lift e))
      where
      e = side-join Y left
      i₀ = side-join Y right

    no-descent : OnTests → (t : Raw) (q : A) → Fits q t
               → (p : A) → Names p (rank t) → Rel m p q → Empty
    no-descent h (roll q k) .q (refl , fit) p np r =
      h (m , k (p , r)) (λ { (p' , np') →
        no-descent h (k (p , r)) p (fit (p , r)) p' np'
          (edge {Y = rank (roll q k)} p' p (m , k (p , r)) np' np (rank-lower q k p r)) })

    omitted : OnTests → (q : A) → Names q (total m) → Empty
    omitted h q nq = finish (accessible (total m) q nq)
      where
      finish : Acc q → Empty
      finish a = h (m , fst a) (λ { (p , np) →
        no-descent h (fst a) q (snd a) p np
          (edge {Y = total m} p q (m , fst a) np nq (inside q a)) })

  impossible : (c : Row → A) → ((i : Row) → FitsRow i (c i)) → Empty
  impossible c law = Local.omitted m code on-tests (c (sum-profile m))
    (λ t → law (sum-profile m) (probe t))
    where
    m : Matrix
    m p q = c (constant p q)

    code : (p q : A) → Iff (E (m p q)) (M p q)
    code p q = law (constant p q) one

    on-tests : OnTests
    on-tests t k = k (c (local-profile t) , λ s → law (local-profile t) (probe s))

  pointwise : Dense d → (i : Row) → NotNot (Σ A (FitsRow i))
  pointwise dn i reject = dn (F i) (λ { (a , ag) → reject
    (a , λ j → snd (ag (X j)) , fst (ag (X j))) })

  joint-impossible : ((i : Row) → Σ A (FitsRow i)) → Empty
  joint-impossible h = impossible (λ i → fst (h i)) (λ i → snd (h i))

  chosen-impossible : (enc : Pred u → A)
                    → ((P : Pred u) (Y : Set u) → Iff (fst (d (enc P) Y)) (fst (P Y)))
                    → Empty
  chosen-impossible enc law = impossible (λ i → enc (F i)) (λ i j → law (F i) (X j))
