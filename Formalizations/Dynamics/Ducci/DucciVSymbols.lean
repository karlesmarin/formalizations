/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVDistribution
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Ducci V. Distribution identities at conductor 45

This file proves the displayed cyclotomic polynomial, the nine multiplicative
identities used to eliminate the dependent symbols in the working basis and the
doubling formula for the even spectral coordinates. The identities hold in
any field containing a primitive 45th root. The products are written without
division and the nonvanishing needed for division is proved separately.

These are the generation relations in Carles Marín's Ducci V, section on
fourteen coordinates. Independence and the density argument are separate.

Technical record. Codex based on GPT-6, version not exposed, effort not exposed
by the interface, Prometeox main thread. The results and their scope are stated above.
-/

@[expose] public section

namespace DucciVSymbols

open Polynomial DucciIVDistribution

/-- The polynomial used in the independent check of the spectral coordinates. -/
theorem cyclotomic_45 (R : Type*) [Ring R] :
    cyclotomic 45 R = X^24 - X^21 + X^15 - X^12 + X^9 - X^3 + 1 := by
  suffices cyclotomic 45 ℤ = X^24 - X^21 + X^15 - X^12 + X^9 - X^3 + 1 by
    rw [← map_cyclotomic_int, this]
    simp
  have h9 : cyclotomic 9 ℤ = X^6 + X^3 + 1 := by
    rw [show 9 = 3 * 3 by rfl, ← cyclotomic_expand_eq_cyclotomic Nat.prime_three (by decide)]
    simp
    ring
  apply mul_right_cancel₀ (cyclotomic_ne_zero 9 ℤ)
  rw [show 45 = 9 * 5 by rfl, ← cyclotomic_expand_eq_cyclotomic_mul (by decide) (by decide), h9]
  simp
  ring

variable {K : Type*} [Field K] {z : K}

/-- Multiplicative value of the symbol written additively in the article. -/
def A (z : K) (i : ℕ) : K := pi (z ^ i)

/-- The symbol is invariant under reversal of the index. -/
theorem reflect (hz : IsPrimitiveRoot z 45) {i j : ℕ} (h : i + j = 45) :
    A z i = A z j := by
  have he : z ^ j = (z ^ i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_add, h, hz.pow_eq_one]
  unfold A pi
  rw [he, inv_inv]
  ring

/-- Division by a nonconstant symbol is legitimate. -/
theorem nonzero (hz : IsPrimitiveRoot z 45) {i : ℕ} (hi : 0 < i) (hi' : i < 45) :
    A z i ≠ 0 := by
  have hn := hz.pow_ne_one_of_pos_of_lt hi.ne' hi'
  rw [A, pi_eq _ (pow_ne_zero _ (hz.ne_zero (by decide)))]
  exact mul_ne_zero (sub_ne_zero.mpr hn.symm) (sub_ne_zero.mpr (Ne.symm (mt inv_eq_one.mp hn)))

/-- The even spectral value is a quotient of two consecutive symbols under doubling. -/
theorem doubling (hz : IsPrimitiveRoot z 45) (i : ℕ) :
    A z (2 * i) = A z i * (2 + z^i + (z^i)⁻¹) := by
  have h := pow_ne_zero i (hz.ne_zero (by decide))
  unfold A pi
  rw [Nat.mul_comm, pow_mul]
  field_simp
  ring

/-- Parametrize the product from Paper IV by the exponents of a primitive root. -/
theorem fibre (hz : IsPrimitiveRoot z 45) (i d q : ℕ) [NeZero q]
    (hd : IsPrimitiveRoot (z^d) q) :
    ∏ k ∈ Finset.range q, A z (i + d*k) = A z (i*q) := by
  classical
  have hq := NeZero.pos q
  rw [show A z (i*q) = pi ((z ^ i) ^ q) by rw [A, pow_mul],
      ← prod_pi hq hd _ (pow_ne_zero _ (hz.ne_zero (by decide)))]
  apply Finset.prod_bij (fun k _ => (z^d)^k)
  · intro k _
    rw [mem_nthRootsFinset hq, ← pow_mul, Nat.mul_comm, pow_mul, hd.pow_eq_one, one_pow]
  · exact fun _ ha _ hb e => hd.injOn_pow ha hb e
  · intro a ha
    obtain ⟨k, hk, hk'⟩ := hd.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hq _).mp ha)
    exact ⟨k, Finset.mem_range.mpr hk, hk'⟩
  · intro k _
    rw [A, pow_add, pow_mul, mul_comm]

theorem three (hz : IsPrimitiveRoot z 45) (i : ℕ) :
    A z i * A z (i+15) * A z (i+30) = A z (i*3) := by
  have h3 : IsPrimitiveRoot (z ^ 15) 3 := hz.pow_of_dvd (by decide) (by decide)
  have he := fibre hz i 15 3 h3
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.mul_zero,
    Nat.add_zero, Nat.mul_one] at he
  exact he

theorem five (hz : IsPrimitiveRoot z 45) (i : ℕ) :
    A z i * A z (i+9) * A z (i+18) * A z (i+27) * A z (i+36) = A z (i*5) := by
  have h5 : IsPrimitiveRoot (z ^ 9) 5 := hz.pow_of_dvd (by decide) (by decide)
  have he := fibre hz i 9 5 h5
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.mul_zero,
    Nat.add_zero, Nat.mul_one] at he
  exact he

/-- The three initial eliminations followed by the six displayed relations, without division. -/
theorem nine_identities (hz : IsPrimitiveRoot z 45) :
    A z 5 * A z 20 * A z 10 = A z 15 ∧
    A z 3 * A z 18 * A z 12 = A z 9 ∧
    A z 6 * A z 9 * A z 21 = A z 18 ∧
    A z 1 * A z 14 * A z 16 = A z 3 ∧
    A z 2 * A z 13 * A z 17 = A z 6 ∧
    A z 4 * A z 13 * A z 14 * A z 22 * A z 5 = A z 20 ∧
    A z 4 * A z 11 * A z 19 = A z 12 ∧
    A z 1 * A z 8 * A z 17 * A z 19 * A z 10 = A z 5 ∧
    A z 7 * A z 8 * A z 22 = A z 21 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← reflect hz (i := 35) (j := 10) rfl]
    exact three hz 5
  · rw [← reflect hz (i := 33) (j := 12) rfl]
    exact three hz 3
  · rw [← reflect hz (i := 36) (j := 9) rfl, mul_right_comm]
    exact three hz 6
  · rw [← reflect hz (i := 31) (j := 14) rfl, mul_right_comm]
    exact three hz 1
  · rw [← reflect hz (i := 32) (j := 13) rfl, mul_right_comm]
    exact three hz 2
  · rw [← reflect hz (i := 31) (j := 14) rfl, ← reflect hz (i := 40) (j := 5) rfl]
    rw [mul_right_comm (A z 4 * A z 13) (A z 31) (A z 22)]
    exact five hz 4
  · rw [← reflect hz (i := 34) (j := 11) rfl, mul_right_comm]
    exact three hz 4
  · rw [← reflect hz (i := 37) (j := 8) rfl, ← reflect hz (i := 28) (j := 17) rfl]
    trans A z 1 * A z 10 * A z 19 * A z 28 * A z 37
    · ac_rfl
    · exact five hz 1
  · rw [← reflect hz (i := 37) (j := 8) rfl, mul_right_comm]
    exact three hz 7

end DucciVSymbols
