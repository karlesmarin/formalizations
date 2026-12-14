/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteChain
public import Formalizations.Physics.GHUX.SieteInf
public import Formalizations.Physics.GHUX.SieteScale

/-!
# Kernel vector of the derivative of `dataMap` (GHU X, T9, gap H4(c))

Affine path `τ ↦ (1 + τ w₀, t + τ w₁, …)` with `f = 1` (mean of `H` equal to one). The seven data
with zero derivative at `τ = 0` give the relations `h1..h8` of `core_inf`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace GHUX.Spectral
namespace Parameters
open GHUX.Siete
noncomputable section

/-- Affine path with `f = 1` at `τ = 0`. -/
def pp (t q r m a b w0 w1 w2 w3 w4 w5 w6 τ : ℝ) : Parameters :=
  ⟨1 + τ * w0, t + τ * w1, q + τ * w2, r + τ * w3, m + τ * w4, a + τ * w5, b + τ * w6⟩

/-- Closed formulas of the seven data (bridge of traces and moments). -/
theorem sd0 (p : Parameters) : p.sevenData 0 = p.Sn := trace_S p
theorem sd1 (p : Parameters) :
    p.sevenData 1 = p.Sn ^ 2 + 2 * (5 * p.un + p.Rn - p.Vn + p.An) := by
  have := trace_T' p
  show p.traceSum 2 = _
  linarith
theorem sd2 (p : Parameters) :
    p.sevenData 2 = p.Sn ^ 4 + 2 * (p.An ^ 2 + 2 * p.Ln +
      Yf p.un p.Rn p.Jn p.Hn p.Vn p.Sn) := by
  have := trace_Y p
  show p.traceSum 4 = _
  linarith
theorem sd3 (p : Parameters) :
    p.sevenData 3 = 9 * (p.Sn * W p.un p.Jn p.Hn p.Vn p.Sn +
      4 * p.bn * (p.Hn ^ 4 * p.t ^ 4 * p.q ^ 2)) := by
  show p.traceSum 9 = _
  rw [traceSum_P p 9 (tr9 p)]
  simp only [P1, P2, P3, P4, P5, P6, P7, P8, P9, cc, raw, center, A, h, D, F, I, s, v, Q, R, N, P,
    Sn, W, bn, Hn, un, Jn, Qn, Rn, Nn, Vn]
  ring
theorem sd4 (p : Parameters) : p.sevenData 4 = p.Nn := moment1 p
theorem sd5 (p : Parameters) : p.sevenData 5 = p.Nn * p.An := moment2 p
theorem sd6 (p : Parameters) : p.sevenData 6 = p.Nn * (p.An ^ 2 + p.Ln) := moment3 p

end
end Parameters
end GHUX.Spectral
