/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralCoefficients
public import Formalizations.Physics.GHUX.SpectralNewton
public import Mathlib.Tactic.IntervalCases

/-!
# Prefixes of powers, observables and center

The equivalence of a prefix of signed power sums with the physical coefficients up to order
thirteen is proved. At fixed scale and shift, passing to the center is triangular with unit
diagonal.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters

def Prefix (p q : Parameters) (n : ℕ) := ∀ i ≤ n, p.data i = q.data i

theorem data_coeff (p : Parameters) {k : ℕ} (hk : k ≤ 13) :
    p.physical.charpolyRev.coeff k = (p.data k : ℂ) := by
  rw [physical,scale_coeff,raw_coeff p hk,data,Complex.ofReal_mul,Complex.ofReal_pow]

theorem traces_iff (p q : Parameters) {n : ℕ} (hn : n ≤ 13) :
    Traces p.physical q.physical n ↔ Prefix p q n := by
  rw [newton_iff]
  unfold Prefix
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [data_coeff p (hi.trans hn),data_coeff q (hi.trans hn),Complex.ofReal_inj]

private theorem raw_step (A : ℝ) (c d : ℕ → ℝ) {k : ℕ} (hk : k ≤ 13)
    (h : ∀ i < k, c i = d i) : raw A c k = raw A d k ↔ c k = d k := by
  interval_cases k
  · rfl
  · rfl
  · simp only [raw,h 0 (by decide),sub_left_inj]
  · simp only [raw,h 1 (by decide),sub_left_inj]
  · simp only [raw,h 2 (by decide),h 0 (by decide),sub_left_inj,add_left_inj]
  · simp only [raw,h 3 (by decide),h 1 (by decide),sub_left_inj,add_left_inj]
  · simp only [raw,h 4 (by decide),h 2 (by decide),h 0 (by decide),sub_left_inj,add_left_inj]
  · simp only [raw,h 5 (by decide),h 3 (by decide),h 1 (by decide),sub_left_inj,add_left_inj]
  · simp only [raw,h 6 (by decide),h 4 (by decide),h 2 (by decide),h 0 (by decide),sub_left_inj,add_left_inj]
  · simp only [raw,h 7 (by decide),h 5 (by decide),h 3 (by decide),h 1 (by decide),sub_left_inj,add_left_inj]
  · simp only [raw,h 8 (by decide),h 6 (by decide),h 4 (by decide),h 2 (by decide),h 0 (by decide),sub_left_inj,add_left_inj]
  · simp only [raw,h 9 (by decide),h 7 (by decide),h 5 (by decide),h 3 (by decide),h 1 (by decide),sub_left_inj,add_left_inj]
  · simp only [raw,h 10 (by decide),h 8 (by decide),h 6 (by decide),h 4 (by decide),h 2 (by decide),h 0 (by decide),sub_left_inj,add_left_inj]
  · simp only [raw,h 11 (by decide),h 9 (by decide),h 7 (by decide),h 5 (by decide),h 3 (by decide),h 1 (by decide),sub_left_inj,add_left_inj]

theorem shifted_iff {p q : Parameters} {n : ℕ} (hn : n ≤ 13)
    (hf : p.f = q.f) (hf₀ : q.f ≠ 0) (hA : p.A = q.A) :
    Prefix p q n ↔ ∀ i ≤ n, p.center i = q.center i := by
  have step (i : ℕ) (hi : i ≤ n)
      (h : ∀ j < i, p.center j = q.center j) :
      p.data i = q.data i ↔ p.center i = q.center i := by
    rw [data,data,hf,hA,mul_right_inj' (pow_ne_zero i hf₀)]
    exact raw_step _ _ _ (hi.trans hn) h
  constructor
  · intro hd i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      apply (step i hi (fun j hj => ih j hj (by omega))).mp
      exact hd i hi
  · intro hc i hi
    exact (step i hi (fun j hj => hc j (by omega))).mpr (hc i hi)

end Parameters
end GHUX.Spectral
