/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.UpperBounds

/-!
# T7. Increments and losses of powers

Sum, difference and multiplication by bounded factors of an increment. A divisor with a lower
bound proportional to a power of ε determines the maximal loss. The increments used in the upper
bound of T7 are treated.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion.Upper
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

variable {x : Obs} {u v : Inc} {k j : ℕ}

namespace Small

theorem congr (hu : Small k u)
    (h : ∀ p q, Good p → Good q → u p q = v p q) : Small k v := by
  obtain ⟨A,hA,hU⟩ := hu
  exact ⟨A,hA,fun e p q hp => by rw [← h p q hp.left hp.right]; exact hU e p q hp⟩

theorem add (hu : Small k u) (hv : Small k v) : Small k (fun p q => u p q + v p q) := by
  obtain ⟨A,hA,hU⟩ := hu
  obtain ⟨B,hB,hV⟩ := hv
  refine ⟨A+B,by positivity,fun e p q hp => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hU e p q hp) (hV e p q hp))

theorem sub (hu : Small k u) (hv : Small k v) : Small k (fun p q => u p q - v p q) := by
  obtain ⟨A,hA,hU⟩ := hu
  obtain ⟨B,hB,hV⟩ := hv
  refine ⟨A+B,by positivity,fun e p q hp => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hU e p q hp) (hV e p q hp))

theorem left (hu : Small k u) (hx : Bd x) : Small k (fun p q => u p q * x p) := by
  obtain ⟨A,hA,hU⟩ := hu
  obtain ⟨B,hB,hX⟩ := hx
  refine ⟨A*B,by positivity,fun e p q hp => ?_⟩
  rw [abs_mul,mul_right_comm A]
  exact mul_le_mul (hU e p q hp) (hX p hp.left) (abs_nonneg _) (mul_nonneg hA.le (hp.cost_nonneg k))

theorem right (hu : Small k u) (hx : Bd x) : Small k (fun p q => u p q * x q) := by
  obtain ⟨A,hA,hU⟩ := hu
  obtain ⟨B,hB,hX⟩ := hx
  refine ⟨A*B,by positivity,fun e p q hp => ?_⟩
  rw [abs_mul,mul_right_comm A]
  exact mul_le_mul (hU e p q hp) (hX q hp.right) (abs_nonneg _) (mul_nonneg hA.le (hp.cost_nonneg k))

theorem loss (hu : Small k u) {c : ℝ} (hc : 0 < c)
    (h : ∀ e p q, Pair e p q → c * e^j * |v p q| ≤ |u p q|) : Small (k+j) v := by
  obtain ⟨A,hA,hU⟩ := hu
  refine ⟨A/c,by positivity,fun e p q hp => ?_⟩
  have he := hp.ep
  apply le_of_mul_le_mul_left _ (show 0 < c * e^j by positivity)
  refine ((h e p q hp).trans (hU e p q hp)).trans_eq ?_
  unfold cost
  rw [pow_add]
  field_simp
  rw [mul_assoc,← mul_pow,mul_one_div_cancel he.ne',one_pow,mul_one]

end Small

end
end GHUX.Condicion.Upper
