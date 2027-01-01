{-# OPTIONS --safe --without-K #-}

-- Consequences of the probe argument (paper, Corollary 3 (cor:nocopy) and Section 5).
-- Idea: the matrix of Theorem 5 (thm:diagonal) is decided entry by entry under double negation; a local double-negation
--   shift would collect the decisions into labels, which Theorem 5 forbids. A single diagonal row forces a clash.
-- Scope: no-retract (Corollary 3, one-sided path form); no-dense-dns (SmallFE, Dense d, DNS over A give Empty);
--   Collision (every Dense decoder forces two opposite diagonal answers on any family T and reflexive test K).
-- Open: whether Dense alone is contradictory (paper, open question 1).
-- The universes are not cumulative.
module ProbeConsequences where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base
open import Probes using (module Proof; no-logical-copy)
open import Lawvere using (Void; void-elim; Iff)

-- The exact one-sided path statement of Corollary 3 (cor:nocopy).
no-retract : {u : Level} → SmallFE u → (A : Set u)
           → (d : A → Pred u) (e : Pred u → A)
           → ((F : Pred u) → d (e F) ≡ F) → Empty
no-retract fe A d e law = no-logical-copy fe A d e
  (λ F X → tr (λ G → fst (G X)) (law F) , tr (λ G → fst (G X)) (rev (law F)))

no-copy : {u : Level} → SmallFE u → Small u (Pred u) → Empty
no-copy fe (A , c) = no-retract fe A (Copy.dec c) (Copy.enc c) (Copy.read-write c)

-- DNS for small proposition-valued families, only over this one A.
DNS : {u : Level} → Set u → Set (lsuc u)
DNS {u} A = (P : A → Set u) → ((a : A) → Prop₀ (P a))
          → ((a : A) → NotNot (P a)) → NotNot ((a : A) → P a)

data Bit {u : Level} : Set u where
  low high : Bit

truth : {u : Level} → Bit {u} → Ω u
truth {u} low = Void {u} , (λ ())
truth {u} high = One {u} , (λ { star star → refl })

data Dec {u : Level} (P : Set u) : Set u where
  yes : P → Dec P
  no : (P → Void {u}) → Dec P

dec-prop : {u : Level} → SmallFE u → {P : Set u} → Prop₀ P → Prop₀ (Dec P)
dec-prop fe h (yes x) (yes y) = ap yes (h x y)
dec-prop {u} fe h (yes x) (no n) = void-elim {u} (n x)
dec-prop {u} fe h (no n) (yes x) = void-elim {u} (n x)
dec-prop {u} fe h (no n) (no m) = ap no (fe {f = n} {g = m} (λ x → void-elim {u} (n x)))

nn-decision : {u : Level} (P : Set u) → NotNot (Dec P)
nn-decision {u} P k = k (no (λ x → raise (k (yes x))))
  where
  raise : Empty → Void {u}
  raise ()

bit : {u : Level} {P : Set u} → Dec P → Bit {u}
bit (yes x) = high
bit (no n) = low

correct : {u : Level} {P : Set u} (a : Dec P) → Iff (fst (truth (bit a))) P
correct (yes x) = (λ _ → x) , (λ _ → star)
correct (no n) = (λ ()) , n

module BooleanMatrix {u : Level} (fe : SmallFE u) (A : Set u) (d : A → Pred u) where
  open Proof fe A d (Bit {u}) truth

  -- A dense decoder forces a particular pointwise doubly-negated
  -- decision problem over A x A to have no joint solution.
  decisions : (p q : A) → NotNot (Dec (M p q))
  decisions p q = nn-decision (M p q)

  no-decisions : Dense d → ((p q : A) → Dec (M p q)) → Empty
  no-decisions dn h = Diagonal.contradiction (dense-cover dn)
    (λ p q → bit (h p q)) (λ p q → correct (h p q))

  no-dense-dns : Dense d → DNS A → Empty
  no-dense-dns dn shift = shift RowDec row-prop row-nn (no-decisions dn)
    where
    RowDec : A → Set u
    RowDec p = (q : A) → Dec (M p q)

    entry : (p q : A) → Prop₀ (Dec (M p q))
    entry p q = dec-prop fe (M-prop p q)

    row-prop : (p : A) → Prop₀ (RowDec p)
    row-prop p = pi-prop fe (entry p)

    row-nn : (p : A) → NotNot (RowDec p)
    row-nn p = shift (λ q → Dec (M p q)) (entry p) (decisions p)

-- A single diagonal row. K can be any small reflexive test on small
-- types, e.g. equivalence. No requirement that K itself be propositional.
module Collision {u : Level} (fe : SmallFE u) (A : Set u) (d : A → Pred u)
                 (T : A → Set u) (K : Set u → Set u → Set u)
                 (here : (X : Set u) → K X X) where

  V : A → Set u
  V a = fst (d a (T a))

  Hit : Set u → Set u
  Hit X = Σ A (λ b → K X (T b) × V b)

  diagonal : Pred u
  diagonal X = (Hit X → Void {u}) , pi-prop fe (λ _ ())

  Clash : Set u
  Clash = Σ A (λ a → (V a → Void {u}) × Hit (T a))

  collision : Dense d → NotNot Clash
  collision dn reject = dn diagonal (λ { (a , ag) → finish a (ag (T a)) })
    where
    finish : (a : A) → Iff (Hit (T a) → Void {u}) (V a) → Empty
    finish a e = void-elim {u} (neg (fst e (λ h → raise (reject (a , neg , h)))))
      where
      neg : V a → Void {u}
      neg v = snd e v (a , here (T a) , v)
      raise : Empty → Void {u}
      raise ()

  -- It suffices to separate opposite answers on the diagonal.
  separates : ((a b : A) → K (T a) (T b) → V b → (V a → Void {u}) → Void {u})
            → Dense d → Empty
  separates sep dn = collision dn
    (λ { (a , n , b , e , v) → void-elim {u} (sep a b e v n) })
