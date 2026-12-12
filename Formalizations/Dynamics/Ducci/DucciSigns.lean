module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Formalizations.Dynamics.Ducci.DucciWPowers

/-!
# Binary coefficients and comparison of signs modulo a number and its double


## Results and constructions

* `DucciSigns.second`
* `DucciSigns.second_mod`
* `DucciSigns.coeff`
* `DucciSigns.odd`
-/

@[expose] public section
namespace DucciSigns
open DucciWPowers

theorem second (e : ℕ) : (twoCoeffs e).2 = 1 - (twoCoeffs e).1 := by
  obtain ⟨ha, hb⟩ := twoCoeffs_exact e
  omega

theorem second_mod (m e : ℕ) :
    ((twoCoeffs e).2 : ZMod m) = 1 - ((twoCoeffs e).1 : ZMod m) := by
  rw [second, Int.cast_sub, Int.cast_one]

private theorem sign_iff (m e δ : ℕ) :
    (3 : ZMod m) ^ e = (-1) ^ δ ↔
      (m : ℤ) ∣ 2 * ((twoCoeffs e).1 - if Even δ then 1 else 0) := by
  have h : 2 * ((twoCoeffs e).1 - if Even δ then 1 else 0) =
      (3 : ℤ) ^ e - (-1) ^ δ := by
    have := (twoCoeffs_exact e).1
    rw [neg_one_pow_eq_ite]
    split <;> omega
  rw [h, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [sub_eq_zero]

theorem coeff (m e δ : ℕ) :
    ((twoCoeffs e).1 : ZMod m) = (if Even δ then 1 else 0) ↔
      (3 : ZMod (2 * m)) ^ e = (-1) ^ δ := by
  rw [sign_iff, Nat.cast_mul, Nat.cast_ofNat, mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [Int.cast_ite, sub_eq_zero]

theorem odd (m e δ : ℕ) (hm : Odd m) :
    (3 : ZMod (2 * m)) ^ e = (-1) ^ δ ↔ (3 : ZMod m) ^ e = (-1) ^ δ := by
  rw [sign_iff, sign_iff, Nat.cast_mul, Nat.cast_ofNat,
    mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)]
  exact hm.coprime_two_right.isCoprime.dvd_mul_left_iff.symm
end DucciSigns
