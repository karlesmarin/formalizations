/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Closed coefficient formulas for powers on the binary and ternary factors


## Results and constructions

* `DucciWPowers.twoCoeffs_exact`
* `DucciWPowers.threeCoeff_exact`
* `DucciWPowers.two_power`
* `DucciWPowers.three_power`
-/

@[expose] public section

namespace DucciWPowers

def twoCoeffs : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | e + 1 => let (a, b) := twoCoeffs e; (2 * a - b, 2 * b - a)

def threeCoeff : ℕ → ℤ
  | 0 => 0
  | e + 1 => 4 * threeCoeff e + 1

theorem twoCoeffs_exact (e : ℕ) :
    2 * (twoCoeffs e).1 = (3 : ℤ)^e + 1 ∧
    2 * (twoCoeffs e).2 = 1 - (3 : ℤ)^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rcases ih with ⟨ha, hb⟩
    simp only [twoCoeffs, pow_succ]
    constructor
    · linear_combination 2 * ha - hb
    · linear_combination 2 * hb - ha

theorem threeCoeff_exact (e : ℕ) : 3 * threeCoeff e = (4 : ℤ)^e - 1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    simp only [threeCoeff, pow_succ]
    linear_combination 4 * ih

theorem two_power {R : Type*} [CommRing R] (u : R) (hu : u * u = 1) (e : ℕ) :
    (2 - u)^e = ((twoCoeffs e).1 : R) + ((twoCoeffs e).2 : R) * u := by
  induction e with
  | zero => simp [twoCoeffs]
  | succ e ih =>
    simp only [pow_succ, ih, twoCoeffs, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    linear_combination - ((twoCoeffs e).2 : R) * hu

theorem three_power {R : Type*} [CommRing R] (j : R) (hj : j * j = 3 * j) (e : ℕ) :
    (1 + j)^e = 1 + (threeCoeff e : R) * j := by
  induction e with
  | zero => simp [threeCoeff]
  | succ e ih =>
    simp only [pow_succ, ih, threeCoeff, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    linear_combination (threeCoeff e : R) * hj

end DucciWPowers
