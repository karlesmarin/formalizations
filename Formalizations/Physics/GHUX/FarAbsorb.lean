/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeCost

/-!
# Absorption of the error of the far windows

Proves the quantitative step from moments to readings if the divided differences are uniformly
close. Treats eight coordinates and gives the order-eight bound when the windows are dilated.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Far

open Finset

theorem absorb {d e C K ρ : ℝ} (hd : 0 ≤ d) (hC : 0 ≤ C)
    (moment divided : Fin 8 → ℝ)
    (hInv : d ≤ C * ∑ i, |moment i|)
    (hErr : ∀ i, |moment i - divided i| ≤ ρ*d)
    (hRead : ∑ i, |divided i| ≤ K*e)
    (hSmall : 8*C*ρ ≤ 1/2) :
    d ≤ 2*C*K*e := by
  have item (i : Fin 8) : |moment i| ≤ |divided i| + ρ*d := by
    have t := abs_add_le (divided i) (moment i - divided i)
    rw [show divided i + (moment i - divided i) = moment i by ring] at t
    linarith [hErr i]
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 8))) => item i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  have h' : (∑ i, |moment i|) ≤ K*e+8*(ρ*d) := by linarith
  have h'' := mul_le_mul_of_nonneg_left h' hC
  have a := mul_le_mul_of_nonneg_right hSmall hd
  calc
    d ≤ 2*(C*(K*e)) := by linarith [show C*(K*e + 8*(ρ*d)) = C*(K*e) + (8*C*ρ)*d by ring]
    _ = _ := by ring

theorem eighth_order {L D K : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (column : Fin 8 → ℝ) (bound : ∀ i, |column i| ≤ K*L^(i.val+1)*D) :
    ∑ i, |column i| ≤ 8*K*L^8*D := by
  have each (i : Fin 8) : |column i| ≤ K*L^8*D := by
    have hi : i.val+1 ≤ 8 := i.isLt
    have h := pow_le_pow_right₀ hL hi
    exact (bound i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hK) hD)
  calc
    _ ≤ ∑ _ : Fin 8, K*L^8*D := Finset.sum_le_sum (fun i _ => each i)
    _ = _ := by simp [mul_assoc, mul_left_comm]

end GHUX.Far
