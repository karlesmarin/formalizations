/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Vanishing of a power derivative when the characteristic divides its exponent


## Results and constructions

* `DucciRamification.derivative_pow_eq_zero_of_char_dvd`
-/

@[expose] public section

namespace DucciRamification

theorem derivative_pow_eq_zero_of_char_dvd {R : Type*} [CommRing R]
    (p q : ℕ) [CharP R p] (hpq : p ∣ q) (Q : Polynomial R) :
    (Q ^ q).derivative = 0 := by
  rw [Polynomial.derivative_pow]
  obtain ⟨k, rfl⟩ := hpq
  simp [Nat.cast_mul]

end DucciRamification
