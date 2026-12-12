module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Multiplicity
public import Formalizations.Dynamics.Ducci.DucciWPowers

/-!
# Divisibility of the ternary coefficient, including exponent zero


## Results and constructions

* `DucciThreeValuation.coeff`
-/

@[expose] public section
namespace DucciThreeValuation

theorem coeff (l e : ℕ) :
    ((DucciWPowers.threeCoeff e : ℤ) : ZMod (3 ^ l)) = 0 ↔ 3 ^ l ∣ e := by
  have hp : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have h3 : emultiplicity (3 : ℤ) 3 = 1 :=
    (Int.natCast_emultiplicity 3 3).trans Nat.prime_three.emultiplicity_self
  have h := Int.emultiplicity_pow_sub_pow (x := 4) (y := 1) Nat.prime_three
    (by decide) (by decide) (by decide) e
  rw [Nat.cast_ofNat, one_pow, ← DucciWPowers.threeCoeff_exact, emultiplicity_mul hp,
    show (4 : ℤ) - 1 = 3 by decide, h3] at h
  have he : emultiplicity (3 : ℤ) (DucciWPowers.threeCoeff e) = emultiplicity 3 e :=
    ENat.add_right_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤) h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat,
    pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, he]

end DucciThreeValuation
