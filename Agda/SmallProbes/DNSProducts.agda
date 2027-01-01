{-# OPTIONS --safe --without-K #-}

-- Local double-negation shift is stable under binary products and restricts along the diagonal.
-- Idea: DNS over A x B is DNS over B row by row (each row product is a small proposition by SmallFE),
-- then DNS over A for the family of rows; the converse restricts a constant-in-b family to the diagonal.
-- Scope: only the DNS of ProbeConsequences (A-indexed families of small propositions); nothing about Dense.
-- Consequence: in BooleanMatrix.no-dense-dns, DNS over A and DNS over A x A are interchangeable.
module DNSProducts where

open import Agda.Primitive using (Level)
open import Agda.Builtin.Sigma
open import Base
open import Lawvere using (Iff)
open import ProbeConsequences using (DNS)

dns-product : {u : Level} → SmallFE u → (A B : Set u) → DNS A → DNS B → DNS (A × B)
dns-product fe A B dA dB P P-prop nn k = dA Row row-prop row-nn (λ h → k (λ ab → h (fst ab) (snd ab)))
  where
  Row : A → Set _
  Row a = (b : B) → P (a , b)

  row-prop : (a : A) → Prop₀ (Row a)
  row-prop a = pi-prop fe (λ b → P-prop (a , b))

  row-nn : (a : A) → NotNot (Row a)
  row-nn a = dB (λ b → P (a , b)) (λ b → P-prop (a , b)) (λ b → nn (a , b))

-- No extensionality needed in this direction.
dns-diagonal : {u : Level} (A : Set u) → DNS (A × A) → DNS A
dns-diagonal A dAA P P-prop nn k =
  dAA (λ ab → P (fst ab)) (λ ab → P-prop (fst ab)) (λ ab → nn (fst ab)) (λ h → k (λ a → h (a , a)))

dns-square : {u : Level} → SmallFE u → (A : Set u) → Iff (DNS A) (DNS (A × A))
dns-square fe A = (λ dA → dns-product fe A A dA dA) , dns-diagonal A
