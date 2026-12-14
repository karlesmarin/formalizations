/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeRead

/-!
# Cost of normalizing by the active portal

Proves that division by the first moment costs only one power of its inverse when the quotient is
bounded. The part of the Dirac mass obtained by a square root uses the same general bound.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

theorem normalizer {p q u v K ε : ℝ} (he : 0 < ε) (hp : ε ≤ p)
    (hq : 0 < q) (hk : |v / q| ≤ K) :
    |u / p - v / q| ≤ (|u-v| + K*|p-q|)/ε := by
  have pp := he.trans_le hp
  have e : u / p - v / q = (u-v+(q-p)*(v/q))/p := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos pp]
  have first := abs_add_le (u-v) ((q-p)*(v/q))
  rw [abs_mul, abs_sub_comm q p] at first
  have next := mul_le_mul_of_nonneg_left hk (abs_nonneg (p-q))
  have up : |u-v+(q-p)*(v/q)| ≤ |u-v|+K*|p-q| := by
    linarith
  exact (div_le_div_of_nonneg_right up pp.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans up) he hp)

theorem portalFloor (p : Point) {ε : ℝ} (he : 0 < ε) (hm : ε ≤ p.m) :
    500^2*ε^2 ≤ p.mass := by
  have h1 := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 500) p.fp.le).mpr p.hf.1
  have h2 := (sq_le_sq₀ he.le p.hm.1.le).mpr hm
  exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)

theorem normalizeRead {ε u v K : ℝ} {a b : Point} (he : 0 < ε) (hm : ε ≤ a.m)
    (hk : |v / b.mass| ≤ K) :
    |u/a.mass-v/b.mass| ≤ (|u-v| + K*|a.mass-b.mass|)/(500^2*ε^2) :=
  normalizer (by positivity) (portalFloor a he hm) (massPos b) hk

end GHUX.Probe
