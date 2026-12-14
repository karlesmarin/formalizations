/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciHClosed
public import Formalizations.Dynamics.Ducci.FormalPapers.EvenLength
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Ducci I: lifting step and Frobenius core

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper.
Lifting of congruences `z ≡ 1 (mod p^j)` to `z^p ≡ 1 (mod p^(j+1))` and the iterated Frobenius
identity in a (possibly noncommutative) algebra.

## Main results

* `DucciI.lem_lift`: if `z ≡ 1 (mod p^j)` then `z^p ≡ 1 (mod p^(j+1))`
* `DucciI.extCore`: core identity `(1+x)^((p^f-1) p^k) * x^(p^k) = 1` in a commutative ring
* `DucciI.extInRing`: the same identity in an algebra

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

/-- Lifting step (Breuer's Lemma 7.2): in a commutative ring, if `z ≡ 1 (mod p^j)` with `j ≥ 1`, then `z^p ≡ 1 (mod p^(j+1))`. -/
theorem lem_lift {R : Type*} [CommRing R] {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) {z : R}
    (hz : (p : R) ^ j ∣ z - 1) : (p : R) ^ (j + 1) ∣ z ^ p - 1 :=
  DucciHClosed.liftStep hp hj hz

section Frobenius

variable {R : Type*} [CommRing R]

/-- Iterated Frobenius modulo `p`: `p ∣ (a+b)^(p^f) - (a^(p^f) + b^(p^f))`. -/
theorem add_pow_prime_pow_dvd {p : ℕ} (hp : p.Prime) (a b : R) (f : ℕ) :
    (p : R) ∣ (a + b) ^ (p ^ f) - (a ^ (p ^ f) + b ^ (p ^ f)) := by
  induction f with
  | zero => simp
  | succ f ih =>
    set A := (a + b) ^ (p ^ f) with hA
    set B := a ^ (p ^ f) + b ^ (p ^ f) with hB
    have h1 : (p : R) ∣ A ^ p - B ^ p := ih.trans (sub_dvd_pow_sub_pow A B p)
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (R := R) (x := a ^ (p ^ f)) (y := b ^ (p ^ f)) hp
    have h2 : B ^ p = a ^ (p ^ (f + 1)) + b ^ (p ^ (f + 1))
        + (p : R) * (a ^ (p ^ f) * b ^ (p ^ f) * r) := by
      rw [hB, hr, pow_succ, pow_mul, pow_mul]; ring
    have h3 : (a + b) ^ (p ^ (f + 1)) = A ^ p := by rw [hA, pow_succ, pow_mul]
    rw [h3]
    have : A ^ p - (a ^ (p ^ (f + 1)) + b ^ (p ^ (f + 1))) = (A ^ p - B ^ p)
        + (p : R) * (a ^ (p ^ f) * b ^ (p ^ f) * r) := by
      rw [h2]; ring
    rw [this]
    exact dvd_add h1 (dvd_mul_right _ _)

/-- Core identity in a commutative ring: if `x^(p^f+1) = 1`, `1 + x` is a unit and `p^(k+1) = 0`, then `(1+x)^((p^f-1) p^k) * x^(p^k) = 1`. -/
theorem extCore {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (k : ℕ) (x : R) (u : Rˣ)
    (hu : (u : R) = 1 + x) (hx : x ^ (p ^ f + 1) = 1) (hc : (p : R) ^ (k + 1) = 0) :
    (u : R) ^ ((p ^ f - 1) * p ^ k) * x ^ (p ^ k) = 1 := by
  have hq : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  have hph : p ^ f - 1 + 1 = p ^ f := by omega
  obtain ⟨w, hw⟩ := add_pow_prime_pow_dvd hp (1 : R) x f
  have hxp : x ^ (p ^ f) * x = 1 := by simpa [pow_succ] using hx
  let z : R := (u : R) ^ (p ^ f - 1) * x
  have hup : (u : R) ^ (p ^ f) = 1 + x ^ (p ^ f) + (p : R) * w := by
    rw [hu]
    have : (1 + x) ^ (p ^ f) = (1 + x) ^ (p ^ f) - (1 ^ (p ^ f) + x ^ (p ^ f))
        + (1 ^ (p ^ f) + x ^ (p ^ f)) := by ring
    rw [this, hw]; simp; ring
  have heq : z * (u : R) = x * (u : R) ^ (p ^ f) := by
    calc z * (u : R) = x * (u : R) ^ (p ^ f - 1 + 1) := by
          simp only [z, pow_succ]; ring
      _ = _ := by rw [hph]
  have hmul : (z - 1) * (u : R) = (p : R) * (x * w) := by
    rw [sub_mul, one_mul, heq, hup, hu]
    linear_combination hxp
  have hz : (p : R) ∣ z - 1 := by
    refine ⟨x * w * (↑u⁻¹ : R), ?_⟩
    rw [← mul_assoc, ← hmul, mul_assoc]
    simp
  obtain ⟨r, hr⟩ := DucciHClosed.liftPow hp hz k
  rw [hc, zero_mul] at hr
  simpa [z, mul_pow, ← pow_mul] using sub_eq_zero.mp hr

end Frobenius

/-- An element of positive period as a unit. -/
def unitOfPositivePeriod {S : Type*} [CommMonoid S] (a : S) (k : ℕ)
    (hk : 0 < k) (ha : a ^ k = 1) : Sˣ :=
  Units.mkOfMulEqOne a (a ^ (k - 1)) (by rw [← pow_succ', Nat.sub_add_cancel hk]; exact ha)

/-- `extCore` in a not necessarily commutative algebra: `x` generates a commutative subalgebra. -/
theorem extInRing {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (k n : ℕ) (hn : 0 < n)
    (hdvd : n ∣ p ^ f + 1) {A : Type*} [Ring A] [Algebra (ZMod (p ^ (k + 1))) A]
    (x : A) (hx : x ^ n = 1) (N : ℕ) (hN : 0 < N) (hu : (1 + x) ^ N = 1) :
    (1 + x) ^ ((p ^ f - 1) * p ^ k) * x ^ (p ^ k) = 1 := by
  let R := ZMod (p ^ (k + 1))
  let S := Algebra.adjoin R ({x} : Set A)
  let : CommRing S :=
    { toRing := Subalgebra.toRing S
      mul_comm := (Algebra.isMulCommutative_adjoin_singleton (R := R) x).is_comm.comm }
  let : Algebra (ZMod (p ^ (k + 1))) S := Subalgebra.algebra S
  let z : S := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hz : z ^ n = 1 := Subtype.ext hx
  have hd : (1 + z) ^ N = 1 := Subtype.ext hu
  let X := unitOfPositivePeriod z n hn hz
  let U := unitOfPositivePeriod (1 + z) N hN hd
  have hroot : z ^ (p ^ f + 1) = 1 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, pow_mul, hz, one_pow]
  have hchar : ((p : S)) ^ (k + 1) = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ (k + 1))) S),
      ZMod.natCast_self, _root_.map_zero]
  have hcore := extCore hp hf k z U rfl hroot hchar
  exact congrArg (fun a : S => (a : A)) hcore

end DucciI
