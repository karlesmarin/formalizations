/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteKernel

/-!
# Directional derivatives of the seven data (GHU X, T9, gap H4(c))

Along the affine path `pp` (with `f = 1` at `τ = 0`), the derivatives at `τ = 0` of the seven
data are explicit polynomials in the directions `w₀..w₆`. From `deriv = 0` come the relations
`h1..h8` of `core_inf`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace GHUX.Spectral
namespace Parameters
open GHUX.Siete
noncomputable section

section
variable (t q r m a b w0 w1 w2 w3 w4 w5 w6 : ℝ)

local notation "P" => fun τ : ℝ => pp t q r m a b w0 w1 w2 w3 w4 w5 w6 τ

theorem d_Sn : deriv (fun τ => (P τ).Sn) 0 = w0 * (a + b) + (w5 + w6) := by
  simp (disch := fun_prop) [pp, Sn, s] <;> ring

theorem d_Hn : deriv (fun τ => (P τ).Hn) 0 = 2 * w0 := by
  simp (disch := fun_prop) [pp, Hn] <;> ring

theorem d_un : deriv (fun τ => (P τ).un) 0 = 2 * w0 * (4 + t ^ 2) + 2 * t * w1 := by
  simp (disch := fun_prop) [pp, un, Hn] <;> ring

theorem d_Jn : deriv (fun τ => (P τ).Jn) 0 = 4 * w0 * t ^ 2 + 2 * t * w1 := by
  simp (disch := fun_prop) [pp, Jn, Hn] <;> ring_nf <;> simp

theorem d_Qn : deriv (fun τ => (P τ).Qn) 0 = 2 * w0 * q ^ 2 + 2 * q * w2 := by
  simp (disch := fun_prop) [pp, Qn, Hn] <;> ring

theorem d_Rn : deriv (fun τ => (P τ).Rn) 0 = 2 * w0 * r ^ 2 + 2 * r * w3 := by
  simp (disch := fun_prop) [pp, Rn, Hn] <;> ring

theorem d_Nn : deriv (fun τ => (P τ).Nn) 0 = 2 * w0 * m ^ 2 + 2 * m * w4 := by
  simp (disch := fun_prop) [pp, Nn, Hn] <;> ring

theorem d_Vn : deriv (fun τ => (P τ).Vn) 0 = 2 * w0 * (a * b) + w5 * b + a * w6 := by
  simp (disch := fun_prop) [pp, Vn] <;> ring

theorem d_bn : deriv (fun τ => (P τ).bn) 0 = w0 * b + w6 := by
  simp (disch := fun_prop) [pp, bn] <;> ring

theorem d_An : deriv (fun τ => (P τ).An) 0 =
    (2 * w0 * m ^ 2 + 2 * m * w4) + (2 * w0 * q ^ 2 + 2 * q * w2) + w0 / 8 := by
  simp (disch := fun_prop) [pp, An, Nn, Zn, Qn, Hn] <;> ring

theorem d_ln : deriv (fun τ => (P τ).ln) 0 = 2 * w0 * (q * r) + q * w3 + r * w2 := by
  simp (disch := fun_prop) [pp, ln, Hn] <;> ring

theorem d_Ln : deriv (fun τ => (P τ).Ln) 0 =
    (2 * w0 * r ^ 2 + 2 * r * w3) / 16 + r ^ 2 * (2 * w0) / 16 +
    (2 * w0 * (4 + t ^ 2) + 2 * t * w1) * q ^ 2 + (4 + t ^ 2) * (2 * w0 * q ^ 2 + 2 * q * w2) +
    (2 * w0) * (q * r) + (2 * w0 * (q * r) + q * w3 + r * w2) := by
  simp (disch := fun_prop) [pp, Ln, Rn, un, Qn, ln, Hn] <;> ring

theorem d_sd0 : deriv (fun τ => (P τ).sevenData 0) 0 = w0 * (a + b) + (w5 + w6) := by
  simp only [sd0]; exact d_Sn t q r m a b w0 w1 w2 w3 w4 w5 w6

theorem d_sd1 : deriv (fun τ => (P τ).sevenData 1) 0 =
    2 * (a + b) * (w0 * (a + b) + (w5 + w6)) + 2 * (5 * (2 * w0 * (4 + t ^ 2) + 2 * t * w1) +
      (2 * w0 * r ^ 2 + 2 * r * w3) - (2 * w0 * (a * b) + w5 * b + a * w6) +
      ((2 * w0 * m ^ 2 + 2 * m * w4) + (2 * w0 * q ^ 2 + 2 * q * w2) + w0 / 8)) := by
  simp (disch := fun_prop) [sd1, pp, Sn, un, Rn, Vn, An, Nn, Zn, Qn, Hn, s] <;> ring

theorem d_sd4 : deriv (fun τ => (P τ).sevenData 4) 0 = 2 * w0 * m ^ 2 + 2 * m * w4 := by
  simp only [sd4]; exact d_Nn t q r m a b w0 w1 w2 w3 w4 w5 w6

theorem d_sd5 : deriv (fun τ => (P τ).sevenData 5) 0 =
    (2 * w0 * m ^ 2 + 2 * m * w4) * (m ^ 2 + q ^ 2 + 1 / 16) +
    m ^ 2 * ((2 * w0 * m ^ 2 + 2 * m * w4) + (2 * w0 * q ^ 2 + 2 * q * w2) + w0 / 8) := by
  simp (disch := fun_prop) [sd5, pp, An, Nn, Zn, Qn, Hn] <;> ring

theorem p0_un : (P 0).un = 4 + t ^ 2 := by simp [pp, un, Hn]
theorem p0_Jn : (P 0).Jn = t ^ 2 := by simp [pp, Jn, Hn]
theorem p0_Hn : (P 0).Hn = 1 := by simp [pp, Hn]
theorem p0_Vn : (P 0).Vn = a * b := by simp [pp, Vn]
theorem p0_Sn : (P 0).Sn = a + b := by simp [pp, Sn, s]
theorem p0_bn : (P 0).bn = b := by simp [pp, bn]
theorem p0_Rn : (P 0).Rn = r ^ 2 := by simp [pp, Rn, Hn]
theorem p0_An : (P 0).An = m ^ 2 + q ^ 2 + 1 / 16 := by simp [pp, An, Nn, Zn, Qn, Hn]; ring
theorem p0_Nn : (P 0).Nn = m ^ 2 := by simp [pp, Nn, Hn]

theorem d_sd2 : deriv (fun τ => (P τ).sevenData 2) 0 =
    4 * (a + b) ^ 3 * (w0 * (a + b) + (w5 + w6)) +
    2 * (2 * (m ^ 2 + q ^ 2 + 1 / 16) *
        ((2 * w0 * m ^ 2 + 2 * m * w4) + (2 * w0 * q ^ 2 + 2 * q * w2) + w0 / 8) +
      2 * ((2 * w0 * r ^ 2 + 2 * r * w3) / 16 + r ^ 2 * (2 * w0) / 16 +
        (2 * w0 * (4 + t ^ 2) + 2 * t * w1) * q ^ 2 +
        (4 + t ^ 2) * (2 * w0 * q ^ 2 + 2 * q * w2) +
        (2 * w0) * (q * r) + (2 * w0 * (q * r) + q * w3 + r * w2)) +
      (2 * (5 * (4 + t ^ 2) + r ^ 2) / 5 *
          (5 * (2 * w0 * (4 + t ^ 2) + 2 * t * w1) + (2 * w0 * r ^ 2 + 2 * r * w3)) +
        8 * r ^ 2 * (2 * w0 * r ^ 2 + 2 * r * w3) / 5 +
        40 * (4 * w0 * t ^ 2 + 2 * t * w1) +
        2 * (a + b) ^ 2 * (2 * w0 * (4 + t ^ 2) + 2 * t * w1) +
        2 * (4 + t ^ 2) * (2 * (a + b) * (w0 * (a + b) + (w5 + w6))) +
        (8 * (2 * w0) - 4 * (2 * w0 * (4 + t ^ 2) + 2 * t * w1) -
          2 * (2 * (a + b) * (w0 * (a + b) + (w5 + w6)))) * (a * b) +
        (8 - 4 * (4 + t ^ 2) - 2 * (a + b) ^ 2) * (2 * w0 * (a * b) + w5 * b + a * w6) +
        2 * (a * b) * (2 * w0 * (a * b) + w5 * b + a * w6))) := by
  simp (disch := fun_prop) [sd2, Yf, pp, Sn, An, Nn, Zn, Qn, Hn, Ln, Rn, un, ln, Jn, Vn, s]
    <;> ring

theorem d_sd6 : deriv (fun τ => (P τ).sevenData 6) 0 =
    (2 * w0 * m ^ 2 + 2 * m * w4) * ((m ^ 2 + q ^ 2 + 1 / 16) ^ 2 +
      (r ^ 2 / 16 + (4 + t ^ 2) * q ^ 2 + q * r)) +
    m ^ 2 * (2 * (m ^ 2 + q ^ 2 + 1 / 16) *
        ((2 * w0 * m ^ 2 + 2 * m * w4) + (2 * w0 * q ^ 2 + 2 * q * w2) + w0 / 8) +
      ((2 * w0 * r ^ 2 + 2 * r * w3) / 16 + r ^ 2 * (2 * w0) / 16 +
        (2 * w0 * (4 + t ^ 2) + 2 * t * w1) * q ^ 2 +
        (4 + t ^ 2) * (2 * w0 * q ^ 2 + 2 * q * w2) +
        (2 * w0) * (q * r) + (2 * w0 * (q * r) + q * w3 + r * w2))) := by
  simp (disch := fun_prop) [sd6, pp, An, Nn, Zn, Qn, Hn, Ln, Rn, un, ln] <;> ring

theorem d_sd3 : deriv (fun τ => (P τ).sevenData 3) 0 =
    9 * ((w0 * (a + b) + (w5 + w6)) * W (4 + t ^ 2) (t ^ 2) 1 (a * b) (a + b) +
      (a + b) * (Wu (4 + t ^ 2) (t ^ 2) 1 (a * b) (a + b) * (2 * w0 * (4 + t ^ 2) + 2 * t * w1) +
        WJ (4 + t ^ 2) (t ^ 2) 1 (a * b) (a + b) * (4 * w0 * t ^ 2 + 2 * t * w1) +
        WH (4 + t ^ 2) (t ^ 2) 1 (a * b) (a + b) * (2 * w0) +
        WV (4 + t ^ 2) (t ^ 2) 1 (a * b) (a + b) * (2 * w0 * (a * b) + w5 * b + a * w6) +
        WS (4 + t ^ 2) (t ^ 2) 1 (a * b) (a + b) * (w0 * (a + b) + (w5 + w6))) +
      4 * ((w0 * b + w6) * (t ^ 4 * q ^ 2) +
        b * (8 * w0 * t ^ 4 * q ^ 2 + 4 * t ^ 3 * w1 * q ^ 2 + 2 * t ^ 4 * q * w2))) := by
  simp (disch := fun_prop) [sd3, W, pp, Sn, bn, Hn, un, Jn, Vn, s]
  simp only [W, Wu, WJ, WH, WV, WS]
  ring

end

end
end Parameters
end GHUX.Spectral
