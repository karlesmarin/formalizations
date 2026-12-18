/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVCert30

/-!
# Ducci IV. Total loss at length thirty

For the specific prime `p = 3394404961`, every return at length 30 has shift divisible
by 30. Thus the group of shifts is exactly the singleton zero and the index is 30.
The five proper admissible divisors have index one by `DucciIVCert30.closures`.

We give a second certificate for the conclusion of the paper. Three roots x, y, t
have the property that the *same* exponents transform 1+x, 1+y, 1+t into a product
equal to one and x, y, t into a primitive root. The spectral relation then forces
that primitive root to the power b to be one. No bound on a or b is needed.
This proves the conclusion for this prime only. It makes no minimality or density
claim and does not rely on the argument by four residues.

Reference. C. Marín, The shifts that survive, Paper IV, section on the certificate
of total loss at length thirty.

Technical record. Codex based on GPT-6, version not exposed, effort not exposed by
the interface, Prometeox main thread. Task and result above. Local model trials
and compiler receipts are recorded separately in the pilot directory.
-/

@[expose] public section

namespace DucciIVLoss30

open DucciIVCert30 (p z pm cast_pow_eq isPrimitiveRoot_z)
open DucciIVIndex (I zero_mem)
open DucciRadical (B)

/-- A product of three powers commutes with raising the factors to a common power. -/
theorem powers_commute {M : Type*} [CommMonoid M] (x y t : M) (u v w a : ℕ) :
    (x ^ u * y ^ v * t ^ w) ^ a = (x ^ a) ^ u * (y ^ a) ^ v * (t ^ a) ^ w := by
  rw [mul_pow, mul_pow, pow_right_comm x u a, pow_right_comm y v a, pow_right_comm t w a]

/-- A multiplicative relation on the eigenvalues constrains the shift exponent. -/
theorem transfer {K : Type*} [CommSemiring K] {x y t : K} {u v w a b : ℕ}
    (hx : (1 + x) ^ a = x ^ b) (hy : (1 + y) ^ a = y ^ b)
    (ht : (1 + t) ^ a = t ^ b)
    (hr : (1 + x) ^ u * (1 + y) ^ v * (1 + t) ^ w = 1) :
    (x ^ u * y ^ v * t ^ w) ^ b = 1 := by
  rw [powers_commute, ← hx, ← hy, ← ht, ← powers_commute, hr, one_pow]

/-- A triple witnessing a primitive root on the shift side excludes all nonzero shifts. -/
theorem obstruction {q n : ℕ} [Fact q.Prime] [NeZero n] {ζ x y t : ZMod q}
    {u v w : ℕ} (hζ : IsPrimitiveRoot ζ n) (hcop : Nat.Coprime q n)
    (hx : x ^ n = 1) (hy : y ^ n = 1) (ht : t ^ n = 1)
    (hx0 : 1 + x ≠ 0) (hy0 : 1 + y ≠ 0) (ht0 : 1 + t ≠ 0)
    (hr : (1 + x) ^ u * (1 + y) ^ v * (1 + t) ^ w = 1)
    (hz : x ^ u * y ^ v * t ^ w = ζ)
    {a b : ℕ} (h : DucciStride.Rel q n a b) : n ∣ b := by
  have spec := (DucciFourier.rel (RingHom.id (ZMod q)) hζ hcop a b).mp h
  apply hζ.dvd_of_pow_eq_one b
  rw [← hz]
  exact transfer (spec x hx hx0) (spec y hy hy0) (spec t ht ht0) hr

/-- Kernel-checkable multiplication of three modular powers in the prime field. -/
theorem product_mod (x y t u v w c : ℕ)
    (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) (hw : w < 2 ^ 64)
    (h : (pm p 64 x u * pm p 64 y v * pm p 64 t w) % p = c) :
    (x : ZMod p) ^ u * (y : ZMod p) ^ v * (t : ZMod p) ^ w = (c : ZMod p) := by
  rw [cast_pow_eq x u _ hu rfl, cast_pow_eq y v _ hv rfl, cast_pow_eq t w _ hw rfl,
    ← Nat.cast_mul, ← Nat.cast_mul, ← ZMod.natCast_mod, h]

/-- If the successor is strictly below p, its image in the field is nonzero. -/
theorem regular (x : ℕ) (h : 1 + x < p) : 1 + (x : ZMod p) ≠ 0 := by
  intro hx
  have h0 : ((1 + x : ℕ) : ZMod p) = 0 := by
    push_cast
    exact hx
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact (Nat.not_dvd_of_pos_of_lt (by omega) h) h0

/-- Three explicit exponents give a multiplicative relation on the eigenvalues. -/
theorem eigenvalues :
    (1 + (z : ZMod p)) ^ 3344903221 * (1 + ((2611683786 : ℕ) : ZMod p)) ^ 2262936640 *
      (1 + ((2711852088 : ℕ) : ZMod p)) ^ 2715523968 = 1 := by
  have h := product_mod (1 + z) (1 + 2611683786) (1 + 2711852088)
    3344903221 2262936640 2715523968 1
    (by decide) (by decide) (by decide) (by decide +kernel)
  push_cast at h
  exact h

/-- On the roots the same product equals the primitive root z. -/
theorem roots :
    (z : ZMod p) ^ 3344903221 * ((2611683786 : ℕ) : ZMod p) ^ 2262936640 *
      ((2711852088 : ℕ) : ZMod p) ^ 2715523968 = (z : ZMod p) := by
  exact product_mod z 2611683786 2711852088 3344903221 2262936640 2715523968 z
    (by decide) (by decide) (by decide) (by decide +kernel)

/-- Every return forces the shift to be a multiple of 30, for arbitrary exponents. -/
theorem shift_dvd {a b : ℕ} (h : DucciStride.Rel p 30 a b) : 30 ∣ b := by
  have root (x : ℕ) (hx : pm p 64 x 30 = 1) : (x : ZMod p) ^ 30 = 1 := by
    rw [cast_pow_eq x 30 1 (by decide) hx, Nat.cast_one]
  exact obstruction isPrimitiveRoot_z (by decide +kernel) isPrimitiveRoot_z.pow_eq_one
    (root 2611683786 (by decide +kernel)) (root 2711852088 (by decide +kernel))
    (regular z (by decide)) (regular 2611683786 (by decide)) (regular 2711852088 (by decide))
    eigenvalues roots h

/-- A divisible representative strictly below the length is zero. -/
theorem only_zero {n : ℕ} [NeZero n] (j : Fin n) (h : n ∣ j.val) : j = 0 := by
  apply Fin.ext
  exact Nat.eq_zero_of_dvd_of_lt h j.isLt

/-- The group of shifts in the paper consists precisely of zero. -/
theorem shifts : B p 30 = {0} := by
  ext j
  constructor
  · rintro ⟨a, _, h⟩
    exact only_zero j (shift_dvd h)
  · rintro (rfl : j = 0)
    exact zero_mem p 30

/-- The index of the group of shifts is 30. -/
theorem index : I p 30 = 30 := by
  rw [I, shifts, Set.ncard_singleton, Nat.div_one]

/-- The five proper closures and total loss at full length for the same prime. -/
theorem total_loss :
    (I p 3 = 1 ∧ I p 5 = 1 ∧ I p 6 = 1 ∧ I p 10 = 1 ∧ I p 15 = 1) ∧
    B p 30 = {0} ∧ I p 30 = 30 := by
  exact ⟨DucciIVCert30.closures, shifts, index⟩

end DucciIVLoss30
