/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteDirec

/-!
# Kernel of the derivative, real part (GHU X, T9, gap H4(c))

If the seven directional derivatives of the data at a point of the box with `f = 1` vanish, the
direction is zero.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters
open GHUX.Siete
noncomputable section

set_option maxHeartbeats 1600000 in
theorem kernel_real {t q r m a b w0 w1 w2 w3 w4 w5 w6 : ℝ}
    (ht0 : (0.4 : ℝ) ≤ t) (ht1 : t ≤ 1.2) (hq0 : (0.1 : ℝ) ≤ q) (hq1 : q ≤ 0.4)
    (hr0 : (0.2 : ℝ) ≤ r) (hr1 : r ≤ 0.5) (hm : 0 < m) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 5000)
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / 100000)
    (e0 : w0 * (a + b) + (w5 + w6) = 0)
    (e1 : 2 * (a + b) * (w0 * (a + b) + (w5 + w6)) + 2 * (5 * (2 * w0 * (4 + t ^ 2) + 2 * t * w1) +
      (2 * w0 * r ^ 2 + 2 * r * w3) - (2 * w0 * (a * b) + w5 * b + a * w6) +
      ((2 * w0 * m ^ 2 + 2 * m * w4) + (2 * w0 * q ^ 2 + 2 * q * w2) + w0 / 8)) = 0)
    (e2 : deriv (fun τ => (pp t q r m a b w0 w1 w2 w3 w4 w5 w6 τ).sevenData 2) 0 = 0)
    (e3 : deriv (fun τ => (pp t q r m a b w0 w1 w2 w3 w4 w5 w6 τ).sevenData 3) 0 = 0)
    (e4 : 2 * w0 * m ^ 2 + 2 * m * w4 = 0)
    (e5 : deriv (fun τ => (pp t q r m a b w0 w1 w2 w3 w4 w5 w6 τ).sevenData 5) 0 = 0)
    (e6 : deriv (fun τ => (pp t q r m a b w0 w1 w2 w3 w4 w5 w6 τ).sevenData 6) 0 = 0) :
    w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0 ∧ w4 = 0 ∧ w5 = 0 ∧ w6 = 0 := by
  rw [d_sd2] at e2
  rw [d_sd3] at e3
  rw [d_sd5] at e5
  rw [d_sd6] at e6
  have hm2 : m ^ 2 ≠ 0 := by positivity
  have hAd : (2 * w0 * m ^ 2 + 2 * m * w4) + (2 * w0 * q ^ 2 + 2 * q * w2) + w0 / 8 = 0 := by
    have : m ^ 2 * ((2 * w0 * m ^ 2 + 2 * m * w4) + (2 * w0 * q ^ 2 + 2 * q * w2) + w0 / 8) = 0 := by
      linear_combination e5 - (m ^ 2 + q ^ 2 + 1 / 16) * e4
    exact (mul_eq_zero.mp this).resolve_left hm2
  have hLd : (2 * w0 * r ^ 2 + 2 * r * w3) / 16 + r ^ 2 * (2 * w0) / 16 +
        (2 * w0 * (4 + t ^ 2) + 2 * t * w1) * q ^ 2 +
        (4 + t ^ 2) * (2 * w0 * q ^ 2 + 2 * q * w2) +
        (2 * w0) * (q * r) + (2 * w0 * (q * r) + q * w3 + r * w2) = 0 := by
    have : m ^ 2 * ((2 * w0 * r ^ 2 + 2 * r * w3) / 16 + r ^ 2 * (2 * w0) / 16 +
        (2 * w0 * (4 + t ^ 2) + 2 * t * w1) * q ^ 2 +
        (4 + t ^ 2) * (2 * w0 * q ^ 2 + 2 * q * w2) +
        (2 * w0) * (q * r) + (2 * w0 * (q * r) + q * w3 + r * w2)) = 0 := by
      linear_combination e6 - ((m ^ 2 + q ^ 2 + 1 / 16) ^ 2 + (r ^ 2 / 16 + (4 + t ^ 2) * q ^ 2 + q * r)) * e4
        - m ^ 2 * 2 * (m ^ 2 + q ^ 2 + 1 / 16) * hAd
    exact (mul_eq_zero.mp this).resolve_left hm2
  have hS0 : 0 ≤ a + b := by linarith
  have hSS : a + b ≤ 21 / 100000 := by linarith
  have hVV : (a + b - b) * b ≤ 3 / 1000000000 := by
    have : (a + b - b) * b = a * b := by ring
    rw [this]
    calc a * b ≤ (1 / 5000) * (1 / 100000) := mul_le_mul ha hb hb0 (by norm_num)
      _ ≤ _ := by norm_num
  obtain ⟨hdb, hdH, hdu, hdR, hdQ⟩ := core_inf (S := a + b) (t := t) (q := q) (r := r) (b := b)
    (dH := 2 * w0) (du := 2 * w0 * (4 + t ^ 2) + 2 * t * w1) (dJ := 4 * w0 * t ^ 2 + 2 * t * w1)
    (dQ := 2 * w0 * q ^ 2 + 2 * q * w2) (dR := 2 * w0 * r ^ 2 + 2 * r * w3)
    (dl := 2 * w0 * (q * r) + q * w3 + r * w2) (dV := 2 * w0 * (a * b) + w5 * b + a * w6)
    (db := w0 * b + w6) hS0 hSS hb0 (by linarith) ht0 ht1 hq0 hq1 hr0 hr1 hVV
    (by linear_combination hAd - e4)
    (by linear_combination (1 / 2 : ℝ) * e1 - (a + b) * e0 - hAd)
    (by ring) (by ring) (by linear_combination hLd)
    (by linear_combination (1 / 2 : ℝ) * e2 - 2 * (a + b) ^ 3 * e0 -
        2 * (m ^ 2 + q ^ 2 + 1 / 16) * hAd - 2 * hLd -
        4 * (a + b) * (4 + t ^ 2 - a * b) * e0)
    (by rw [show (a + b - b) * b = a * b by ring]
        linear_combination (1 / 9 : ℝ) * e3 -
          (W (4 + t ^ 2) (t ^ 2) 1 (a * b) (a + b) +
            (a + b) * WS (4 + t ^ 2) (t ^ 2) 1 (a * b) (a + b)) * e0 -
          4 * b * t ^ 4 * (hAd - e4))
    (by linear_combination b * e0)
  have w0z : w0 = 0 := by linarith
  have ht : t ≠ 0 := by intro h; rw [h] at ht0; norm_num at ht0
  have hq : q ≠ 0 := by intro h; rw [h] at hq0; norm_num at hq0
  have hr : r ≠ 0 := by intro h; rw [h] at hr0; norm_num at hr0
  have hm' : m ≠ 0 := hm.ne'
  have w1z : w1 = 0 := by
    have : t * w1 = 0 := by rw [w0z] at hdu; linarith
    exact (mul_eq_zero.mp this).resolve_left ht
  have w3z : w3 = 0 := by
    have : r * w3 = 0 := by rw [w0z] at hdR; linarith
    exact (mul_eq_zero.mp this).resolve_left hr
  have w2z : w2 = 0 := by
    have : q * w2 = 0 := by rw [w0z] at hdQ; linarith
    exact (mul_eq_zero.mp this).resolve_left hq
  have w4z : w4 = 0 := by
    have : m * w4 = 0 := by rw [w0z] at e4; linarith
    exact (mul_eq_zero.mp this).resolve_left hm'
  have w6z : w6 = 0 := by rw [w0z] at hdb; linarith
  have w5z : w5 = 0 := by rw [w0z, w6z] at e0; linarith
  exact ⟨w0z, w1z, w2z, w3z, w4z, w5z, w6z⟩

end
end Parameters
end GHUX.Spectral
