/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín and OpenAI Codex (AI assistant)
Model: Codex (version and reasoning effort not exposed), main thread.
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# The algebraic core of the prime-power Ducci shift

* `primePowerAlgebraShift` proves the alternating shift identity over prime-power scalars.
* `twoPrimeComponents` combines the identities in two components.
-/

@[expose] public section

namespace DucciHClosed

variable {R : Type*} [CommRing R]

theorem liftStep {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) {z : R}
    (hz : (p : R) ^ j ∣ z - 1) : (p : R) ^ (j + 1) ∣ z ^ p - 1 := by
  let a := z - 1
  obtain ⟨w, hw⟩ := hz
  have ha : a = (p : R) ^ j * w := hw
  have h₁ : (p : R) ^ (j + 1) ∣ a ^ p := by
    rw [ha, mul_pow, ← pow_mul]
    have hle : j + 1 ≤ j * p := calc
      j + 1 ≤ j + j := Nat.add_le_add_left hj j
      _ = j * 2 := (Nat.mul_two j).symm
      _ ≤ j * p := Nat.mul_le_mul_left j hp.two_le
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hle) _
  have h₂ : (p : R) ^ (j + 1) ∣ (p : R) * a := by
    rw [ha, ← mul_assoc, ← pow_succ']
    exact dvd_mul_right _ _
  have h := hp.dvd_add_pow_sub_pow_of_dvd (x := a) (y := (1 : R)) h₁ h₂
  simpa [a] using h

theorem liftPow {p : ℕ} (hp : p.Prime) {z : R} (hz : (p : R) ∣ z - 1) (k : ℕ) :
    (p : R) ^ (k + 1) ∣ z ^ (p ^ k) - 1 := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ p, pow_mul]
    exact liftStep hp (by omega) ih

theorem primeShiftCore {p : ℕ} (hp : p.Prime) (k : ℕ) (x : R) (u : Rˣ)
    (hu : (u : R) = 1 + x) (hx : x ^ (p + 1) = 1)
    (hc : (p : R) ^ (k + 1) = 0) :
    (u : R) ^ ((p - 1) * p ^ k) * x ^ (p ^ k) = 1 := by
  have hph : p - 1 + 1 = p := by have := hp.two_le; omega
  obtain ⟨w, hw⟩ := exists_add_pow_prime_eq (R := R) (x := (1 : R)) (y := x) hp
  have hxp : x ^ p * x = 1 := by simpa [pow_succ] using hx
  let z : R := (u : R) ^ (p - 1) * x
  have heq : z * (u : R) = x * (1 + x ^ p + (p : R) * 1 * x * w) := by
    calc
      z * (u : R) = x * (u : R) ^ (p - 1 + 1) := by
        simp only [z, pow_succ]
        ring
      _ = x * (u : R) ^ p := by rw [hph]
      _ = _ := by rw [hu, hw, one_pow]
  have hmul : (z - 1) * (u : R) = (p : R) * (x * x * w) := by
    rw [sub_mul, one_mul, heq, hu]
    linear_combination hxp
  have hz : (p : R) ∣ z - 1 := by
    refine ⟨x * x * w * (↑u⁻¹ : R), ?_⟩
    rw [← mul_assoc, ← hmul, mul_assoc]
    simp
  obtain ⟨r, hr⟩ := liftPow hp hz k
  rw [hc, zero_mul] at hr
  simpa [z, mul_pow, ← pow_mul] using sub_eq_zero.mp hr

theorem shiftPowerParity {p : ℕ} (x : Rˣ) (hx : x ^ (p + 1) = 1) (k : ℕ) :
    x ^ (p ^ k) = if k % 2 = 0 then x else x⁻¹ := by
  have hxp : x ^ p = x⁻¹ := calc
    x ^ p = (x ^ p * x) * x⁻¹ := by simp [mul_assoc]
    _ = x⁻¹ := by rw [← pow_succ, hx, one_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ p, pow_mul, ih]
    by_cases h : k % 2 = 0
    · have h' : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h', hxp]
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [h, h', inv_pow, hxp]

theorem primeShiftAlternating {p : ℕ} (hp : p.Prime) (k : ℕ) (x u : Rˣ)
    (hu : (u : R) = 1 + (x : R)) (hx : x ^ (p + 1) = 1)
    (hc : (p : R) ^ (k + 1) = 0) :
    u ^ ((p - 1) * p ^ k) = if k % 2 = 0 then x⁻¹ else x := by
  have hxR : (x : R) ^ (p + 1) = 1 := by
    simpa using congrArg (fun y : Rˣ => (y : R)) hx
  have h : u ^ ((p - 1) * p ^ k) * x ^ (p ^ k) = 1 := by
    apply Units.ext
    simpa using primeShiftCore hp k (x : R) u hu hxR hc
  have h' : u ^ ((p - 1) * p ^ k) = (x ^ (p ^ k))⁻¹ := calc
    _ = (u ^ ((p - 1) * p ^ k) * x ^ (p ^ k)) * (x ^ (p ^ k))⁻¹ := by
      simp [mul_assoc]
    _ = _ := by rw [h, one_mul]
  rw [h', shiftPowerParity x hx k]
  split <;> simp

theorem componentForTwoPrimes (d h : Rˣ) (a b : ℕ)
    (h4 : h ^ 4 = 1) (ha : d ^ a = h ∨ d ^ a = h⁻¹) :
    d ^ (a * (4 * b + 2)) = h ^ 2 := by
  have hpow : h ^ (4 * b + 2) = h ^ 2 := by rw [pow_add, pow_mul, h4, one_pow, one_mul]
  have hinv : (h⁻¹) ^ (4 * b + 2) = h ^ 2 := by
    rw [inv_pow, hpow]
    have hsq : h ^ 2 * h ^ 2 = 1 := by rw [← pow_add]; exact h4
    calc
      (h ^ 2)⁻¹ = (h ^ 2)⁻¹ * (h ^ 2 * h ^ 2) := by rw [hsq, mul_one]
      _ = h ^ 2 := by simp [← mul_assoc]
  rw [pow_mul]
  rcases ha with ha | ha
  · rw [ha, hpow]
  · rw [ha, hinv]

theorem primePowerAlgebraShift {p n : ℕ} (hp : p.Prime) (k : ℕ)
    [Algebra (ZMod (p ^ (k + 1))) R] (x u : Rˣ) (hu : (u : R) = 1 + (x : R))
    (hn : n ∣ p + 1) (hx : x ^ n = 1) :
    u ^ ((p - 1) * p ^ k) = if k % 2 = 0 then x⁻¹ else x := by
  have hroot : x ^ (p + 1) = 1 := by
    obtain ⟨q, hq⟩ := hn
    rw [hq, pow_mul, hx, one_pow]
  have hchar : (p : R) ^ (k + 1) = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ (k + 1))) R),
      ZMod.natCast_self, map_zero]
  exact primeShiftAlternating hp k x u hu hroot hchar

theorem twoPrimeComponents {S : Type*} [CommRing S]
    (d₁ h₁ : Rˣ) (d₂ h₂ : Sˣ) (b₁ b₂ : ℕ)
    (hh₁ : h₁ ^ 4 = 1) (hh₂ : h₂ ^ 4 = 1)
    (hd₁ : d₁ ^ (4 * b₁ + 2) = h₁ ∨ d₁ ^ (4 * b₁ + 2) = h₁⁻¹)
    (hd₂ : d₂ ^ (4 * b₂ + 2) = h₂ ∨ d₂ ^ (4 * b₂ + 2) = h₂⁻¹) :
    (d₁, d₂) ^ ((4 * b₁ + 2) * (4 * b₂ + 2)) = (h₁ ^ 2, h₂ ^ 2) := by
  apply Prod.ext
  · exact componentForTwoPrimes d₁ h₁ _ _ hh₁ hd₁
  · change d₂ ^ ((4 * b₁ + 2) * (4 * b₂ + 2)) = h₂ ^ 2
    rw [Nat.mul_comm]
    exact componentForTwoPrimes d₂ h₂ _ _ hh₂ hd₂


end DucciHClosed

