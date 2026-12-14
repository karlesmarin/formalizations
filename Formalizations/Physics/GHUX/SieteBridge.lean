/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteAlgebra
public import Formalizations.Physics.GHUX.SieteTraces

/-!
# Bridge of the traces with the normalized formulas (GHU X, T9, gap H2)

`traceSum p k = f^k · P_k(c)` and the identities `T`, `Y` and `eq:nueve`, with
`H = f²`, `u = H(4+t²)`, `J = H²t²`, `(Q,R,N) = H(q²,r²,m²)`, `S = f(α+β)`, `V = f²αβ`,
`b = fβ`, `Z_a = Q + H/16`, `A = N + Z_a`, `L = HR/16 + uQ + H·(H q r)`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace GHUX.Spectral
namespace Parameters
open GHUX.Siete
noncomputable section

theorem traceSum_eq (p : Parameters) (k : ℕ) :
    p.traceSum k = p.f ^ k * ((p.unitMatrix ^ k).trace).re := by
  unfold traceSum physical
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul]
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem traceSum_P (p : Parameters) (k : ℕ) {x : ℝ} (hk : ((p.unitMatrix ^ k).trace) = (x : ℂ)) :
    p.traceSum k = p.f ^ k * x := by
  rw [traceSum_eq, hk, Complex.ofReal_re]

/-- `p₂`: `T = (p₂ − S²)/2 − A = 5u + R − V`. -/
theorem trace_T (p : Parameters) :
    (p.traceSum 2 - (p.f * (p.a + p.b)) ^ 2) / 2 -
        (p.f ^ 2 * p.m ^ 2 + (p.f ^ 2 * p.q ^ 2 + p.f ^ 2 / 16)) =
      5 * (p.f ^ 2 * (4 + p.t ^ 2)) + p.f ^ 2 * p.r ^ 2 - p.f ^ 2 * p.a * p.b := by
  rw [traceSum_P p 2 (tr2 p)]
  simp only [P1, P2, cc, raw, center, A, h, D, F, I, s, v, Q, R, N, P]
  ring

/-- Normalized quantities of `app:siete`. -/
def Hn (p : Parameters) : ℝ := p.f ^ 2
def un (p : Parameters) : ℝ := p.Hn * (4 + p.t ^ 2)
def Jn (p : Parameters) : ℝ := p.Hn ^ 2 * p.t ^ 2
def Qn (p : Parameters) : ℝ := p.Hn * p.q ^ 2
def Rn (p : Parameters) : ℝ := p.Hn * p.r ^ 2
def Nn (p : Parameters) : ℝ := p.Hn * p.m ^ 2
def Sn (p : Parameters) : ℝ := p.f * (p.a + p.b)
def Vn (p : Parameters) : ℝ := p.f ^ 2 * p.a * p.b
def bn (p : Parameters) : ℝ := p.f * p.b
def Zn (p : Parameters) : ℝ := p.Qn + p.Hn / 16
def An (p : Parameters) : ℝ := p.Nn + p.Zn
/-- `ℓ = √(QR) = H q r` (in the box `q, r > 0`). -/
def ln (p : Parameters) : ℝ := p.Hn * p.q * p.r
def Ln (p : Parameters) : ℝ := p.Hn * p.Rn / 16 + p.un * p.Qn + p.Hn * p.ln

/-- `Y = (p₄ − S⁴)/2 − A² − 2L`. -/
theorem trace_Y (p : Parameters) :
    (p.traceSum 4 - p.Sn ^ 4) / 2 - p.An ^ 2 - 2 * p.Ln =
      Yf p.un p.Rn p.Jn p.Hn p.Vn p.Sn := by
  rw [traceSum_P p 4 (tr4 p)]
  simp only [P1, P2, P3, P4, cc, raw, center, A, h, D, F, I, s, v, Q, R, N, P, Sn, An, Ln, Yf,
    Hn, un, Jn, Qn, Rn, Nn, Vn, Zn, ln]
  ring

/-- `eq:nueve`: `p₉/9 = S W + 4 b E`, `E = J² Q/H`. -/
theorem trace_nine (p : Parameters) (hf : p.f ≠ 0) :
    p.traceSum 9 / 9 = p.Sn * W p.un p.Jn p.Hn p.Vn p.Sn + 4 * p.bn * Eterm p.Jn p.Qn p.Hn := by
  have hH : p.Hn ≠ 0 := pow_ne_zero 2 hf
  have hE : Eterm p.Jn p.Qn p.Hn = p.Hn ^ 4 * p.t ^ 4 * p.q ^ 2 := by
    simp only [Eterm, Jn, Qn]; field_simp
  rw [hE, traceSum_P p 9 (tr9 p)]
  simp only [P1, P2, P3, P4, P5, P6, P7, P8, P9, cc, raw, center, A, h, D, F, I, s, v, Q, R, N, P,
    Sn, W, bn, Hn, un, Jn, Qn, Rn, Nn, Vn]
  ring

end
end Parameters
end GHUX.Spectral
