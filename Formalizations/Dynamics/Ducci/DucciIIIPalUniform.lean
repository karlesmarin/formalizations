/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# Ducci III: two elementary facts behind the uniformity of the dyadic vectors

Every nonzero subspace of the functions `ZMod (2 ^ k) → ZMod 2` stable under the cyclic shift
contains the all-ones vector: in characteristic two `(σ - 1) ^ (2 ^ k) = σ ^ (2 ^ k) - 1 = 0`, and
the fixed vectors of the shift are the constants. Also the cyclotomic polynomial `Φ_{2 ^ (n + 2)}`
takes the value `2` at `-1`. The independence of Kummer type, the lifting modulo `2 ^ h`, the Galois
action on the roots and the Chebotarev argument are not formalized here.

## Main results

* `DucciIIIPalUniform.shift_sub_one_pow`: `(σ - 1) ^ (2 ^ k) = 0` for the cyclic shift `σ` in characteristic two
* `DucciIIIPalUniform.ones_mem`: a nonzero shift-stable subspace contains the all-ones vector
* `DucciIIIPalUniform.cyclotomic_two_pow_neg_one`: `Φ_{2 ^ (n + 2)}(-1) = 2`

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; Lemma `lem:paluniforme`.
-/

@[expose] public section

namespace DucciIIIPalUniform

open Polynomial

/-- The cyclic shift on `ZMod r → ZMod 2`, `(σ v) i = v (i + 1)`. -/
def shift (r : ℕ) : Module.End (ZMod 2) (ZMod r → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (fun i : ZMod r => i + 1)

theorem shift_apply (r : ℕ) (v : ZMod r → ZMod 2) (i : ZMod r) :
    shift r v i = v (i + 1) := rfl

theorem shift_pow_apply (r : ℕ) (j : ℕ) (v : ZMod r → ZMod 2) (i : ZMod r) :
    (shift r ^ j) v i = v (i + (j : ZMod r)) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih, shift_apply, Nat.cast_succ, add_assoc]

theorem shift_pow_self (k : ℕ) : shift (2 ^ k) ^ (2 ^ k) = 1 := by
  apply LinearMap.ext; intro v; funext i
  rw [shift_pow_apply]
  simp

private theorem zmod_two_mul_eq_zero : ∀ a b : ZMod 2, a * b = 0 → b ≠ 0 → a = 0 := by decide

theorem shift_sub_one_pow (k : ℕ) : (shift (2 ^ k) - 1) ^ (2 ^ k) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial (ZMod (2 ^ k) → ZMod 2) := by
    have : Nonempty (ZMod (2 ^ k)) := ⟨0⟩
    infer_instance
  have : CharP (Module.End (ZMod 2) (ZMod (2 ^ k) → ZMod 2)) 2 := by
    refine charP_of_injective_algebraMap (R := ZMod 2) ?_ 2
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨v, hv⟩ := exists_ne (0 : ZMod (2 ^ k) → ZMod 2)
    have := LinearMap.congr_fun ha v
    rw [Algebra.algebraMap_eq_smul_one] at this
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hi' := congrFun this i
    simp only [LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, Pi.zero_apply] at hi'
    simp only [Pi.zero_apply] at hi
    exact zmod_two_mul_eq_zero a (v i) hi' hi
  have : ExpChar (Module.End (ZMod 2) (ZMod (2 ^ k) → ZMod 2)) 2 := ExpChar.prime Nat.prime_two
  rw [sub_pow_char_pow_of_commute 2 k (Commute.one_right _), shift_pow_self, one_pow, sub_self]

/-- Every nonzero subspace of `(ZMod 2)^(2^k)` stable under the cyclic shift contains the all-ones
vector. -/
theorem ones_mem (k : ℕ) (W : Submodule (ZMod 2) (ZMod (2 ^ k) → ZMod 2))
    (hW : ∀ v ∈ W, shift (2 ^ k) v ∈ W) (hne : W ≠ ⊥) :
    (fun _ => (1 : ZMod 2)) ∈ W := by
  classical
  set T : Module.End (ZMod 2) (ZMod (2 ^ k) → ZMod 2) := shift (2 ^ k) - 1 with hT
  have hTW : ∀ v ∈ W, T v ∈ W := fun v hv => by
    simpa [hT, sub_eq_add_neg] using W.sub_mem (hW v hv) hv
  have hTpow : ∀ j, ∀ v ∈ W, (T ^ j) v ∈ W := by
    intro j
    induction j with
    | zero => intro v hv; simpa using hv
    | succ j ih => intro v hv; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hTW v hv)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hex : ∃ j, (T ^ j) w = 0 := ⟨2 ^ k, by rw [hT, shift_sub_one_pow]; simp⟩
  have hj0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    simp at this
    exact hw0 this
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  set u := (T ^ j) w with hu
  have huW : u ∈ W := hTpow j w hwW
  have hu0 : u ≠ 0 := by
    intro h
    exact Nat.find_min hex (by omega : j < Nat.find hex) h
  have hTu : T u = 0 := by
    have := Nat.find_spec hex
    rw [hj, pow_succ', Module.End.mul_apply] at this
    exact this
  have hfix : ∀ i : ZMod (2 ^ k), u (i + 1) = u i := by
    intro i
    have := congrFun hTu i
    simpa [hT, shift, sub_eq_zero] using this
  have hconst : ∀ n : ℕ, u (n : ZMod (2 ^ k)) = u 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hfix, ih]
  have hall : ∀ i : ZMod (2 ^ k), u i = u 0 := fun i => by
    simpa using hconst i.val
  have hu00 : u 0 ≠ 0 := by
    intro h
    apply hu0
    funext i
    rw [hall i, h]; rfl
  have h1 : u 0 = 1 := by
    generalize u 0 = a at hu00
    revert a; decide
  have : u = fun _ => 1 := by
    funext i; rw [hall i, h1]
  rw [← this]
  exact huW

/-- `Φ_{2^(n+2)}(-1) = 2`. -/
theorem cyclotomic_two_pow_neg_one (n : ℕ) : (cyclotomic (2 ^ (n + 2)) ℤ).eval (-1) = 2 := by
  rw [cyclotomic_prime_pow_eq_geom_sum (n := n + 1) Nat.prime_two]
  simp [Finset.sum_range_succ, pow_succ, Even.neg_pow]

end DucciIIIPalUniform
