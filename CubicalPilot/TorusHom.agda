{-# OPTIONS --safe --cubical --guardedness #-}

module TorusHom where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (congFunct)
open import Cubical.Data.Int
open import Cubical.Data.Sigma
open import Cubical.HITs.S1.Base using (winding; winding-hom)
open import Cubical.HITs.Torus.Base using (Torus; ΩTorus; t2c; windingTorus)

-- This is the missing composition of two existing circle homomorphisms.
-- It must be checked with a compatible Agda/Cubical toolchain before use.
windingTorus-hom : (p q : ΩTorus) →
  windingTorus (p ∙ q) ≡
    ((windingTorus p .fst + windingTorus q .fst) ,
     (windingTorus p .snd + windingTorus q .snd))
windingTorus-hom p q i = (horizontal i , vertical i)
  where
  horizontal :
    winding (λ j → t2c ((p ∙ q) j) .fst) ≡
    winding (λ j → t2c (p j) .fst) + winding (λ j → t2c (q j) .fst)
  horizontal =
    cong winding (congFunct (λ x → t2c x .fst) p q)
    ∙ winding-hom (λ j → t2c (p j) .fst) (λ j → t2c (q j) .fst)

  vertical :
    winding (λ j → t2c ((p ∙ q) j) .snd) ≡
    winding (λ j → t2c (p j) .snd) + winding (λ j → t2c (q j) .snd)
  vertical =
    cong winding (congFunct (λ x → t2c x .snd) p q)
    ∙ winding-hom (λ j → t2c (p j) .snd) (λ j → t2c (q j) .snd)
