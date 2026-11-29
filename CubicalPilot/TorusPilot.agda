{-# OPTIONS --safe --cubical --guardedness #-}

module TorusPilot where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int
open import Cubical.HITs.Torus.Base

-- A route with a cancelled horizontal detour and two vertical turns.
route : ΩTorus
route = line1 ∙ line2 ∙ sym line1 ∙ line2 ∙ line1

route-winding : windingTorus route ≡ (pos 1 , pos 2)
route-winding = refl
