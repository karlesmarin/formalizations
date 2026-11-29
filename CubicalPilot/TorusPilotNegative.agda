{-# OPTIONS --safe --cubical --guardedness #-}

module TorusPilotNegative where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int
open import Cubical.HITs.Torus.Base
open import TorusPilot

-- Deliberately false: the route has two vertical turns, not one.
wrong-winding : windingTorus route ≡ (pos 1 , pos 1)
wrong-winding = refl
