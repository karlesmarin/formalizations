/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoLink
public import Formalizations.Physics.GHUX.PesoMargins

/-!
# Bounds on the means of two points of the box (GHU X, T8)

`Cd` gathers the hypotheses on two points `(H, t, q, r, n)` of the box (with `n = m²`), `H` of
mean one and the same trace `5u + R + N`. `wm` is the mean weighted by `H`.
Each lemma translates a bound of the appendix (`cotasactivas.tex`, lines 86-135) to `ptOf`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

structure Cd (H1 t1 q1 r1 n1 H2 t2 q2 r2 n2 : ℝ) : Prop where
  hs : H1 + H2 = 2
  H1p : 0 < H1
  H2p : 0 < H2
  t1l : (2/5 : ℝ) ≤ t1
  t1u : t1 ≤ 6/5
  t2l : (2/5 : ℝ) ≤ t2
  t2u : t2 ≤ 6/5
  q1l : (1/10 : ℝ) ≤ q1
  q1u : q1 ≤ 2/5
  q2l : (1/10 : ℝ) ≤ q2
  q2u : q2 ≤ 2/5
  r1l : (1/5 : ℝ) ≤ r1
  r1u : r1 ≤ 1/2
  r2l : (1/5 : ℝ) ≤ r2
  r2u : r2 ≤ 1/2
  n1l : 0 ≤ n1
  n1u : n1 ≤ 1/625
  n2l : 0 ≤ n2
  n2u : n2 ≤ 1/625
  tr : H1 * (5 * (4 + t1 ^ 2) + r1 ^ 2 + n1) = H2 * (5 * (4 + t2 ^ 2) + r2 ^ 2 + n2)

/-- Mean weighted by `H`. -/
noncomputable def wm (H1 H2 x y : ℝ) : ℝ := (H1 * x + H2 * y) / 2

theorem wm_mem {H1 H2 x y lo hi : ℝ} (hs : H1 + H2 = 2) (h1 : 0 < H1) (h2 : 0 < H2)
    (hx : lo ≤ x) (hx' : x ≤ hi) (hy : lo ≤ y) (hy' : y ≤ hi) :
    lo ≤ wm H1 H2 x y ∧ wm H1 H2 x y ≤ hi := by
  unfold wm
  have e1 : lo * H1 + lo * H2 = 2 * lo := by rw [← mul_add, hs]; ring
  have e2 : hi * H1 + hi * H2 = 2 * hi := by rw [← mul_add, hs]; ring
  constructor <;>
    nlinarith [mul_nonneg h1.le (sub_nonneg.2 hx), mul_nonneg h2.le (sub_nonneg.2 hy),
      mul_nonneg h1.le (sub_nonneg.2 hx'), mul_nonneg h2.le (sub_nonneg.2 hy')]

namespace Cd
variable {H1 t1 q1 r1 n1 H2 t2 q2 r2 n2 : ℝ} (c : Cd H1 t1 q1 r1 n1 H2 t2 q2 r2 n2)
include c

theorem H1b : (0.84 : ℝ) < H1 ∧ H1 < 1.16 := by
  have a1 : (20.84:ℝ) ≤ 5 * (4 + t1 ^ 2) + r1 ^ 2 + n1 := by nlinarith [c.t1l, c.r1l, c.n1l]
  have a2 : 5 * (4 + t1 ^ 2) + r1 ^ 2 + n1 ≤ 27.4516 := by nlinarith [c.t1u, c.r1u, c.n1u, c.t1l, c.r1l]
  have b1 : (20.84:ℝ) ≤ 5 * (4 + t2 ^ 2) + r2 ^ 2 + n2 := by nlinarith [c.t2l, c.r2l, c.n2l]
  have b2 : 5 * (4 + t2 ^ 2) + r2 ^ 2 + n2 ≤ 27.4516 := by nlinarith [c.t2u, c.r2u, c.n2u, c.t2l, c.r2l]
  exact m_H H1 H2 _ _ c.hs c.tr a1 a2 b1 b2

theorem H2b : (0.84 : ℝ) < H2 ∧ H2 < 1.16 := by
  have := c.H1b
  constructor <;> linarith [c.hs, this.1, this.2]

/-- `ū = ⟨H A⟩ ∈ [4.16, 5.44]`. -/
theorem u_mean : (4.16:ℝ) ≤ wm H1 H2 (4 + t1 ^ 2) (4 + t2 ^ 2) ∧
    wm H1 H2 (4 + t1 ^ 2) (4 + t2 ^ 2) ≤ 5.44 :=
  wm_mem c.hs c.H1p c.H2p (by nlinarith [c.t1l]) (by nlinarith [c.t1u, c.t1l])
    (by nlinarith [c.t2l]) (by nlinarith [c.t2u, c.t2l])

/-- `R̄ ∈ [0.04, 0.25]`. -/
theorem R_mean : (0.04:ℝ) ≤ wm H1 H2 (r1 ^ 2) (r2 ^ 2) ∧ wm H1 H2 (r1 ^ 2) (r2 ^ 2) ≤ 0.25 :=
  wm_mem c.hs c.H1p c.H2p (by nlinarith [c.r1l]) (by nlinarith [c.r1u, c.r1l])
    (by nlinarith [c.r2l]) (by nlinarith [c.r2u, c.r2l])

/-- `P̄ ∈ [0.05, 0.41]`. -/
theorem P_mean : (0.05:ℝ) ≤ wm H1 H2 (q1 ^ 2 + r1 ^ 2) (q2 ^ 2 + r2 ^ 2) ∧
    wm H1 H2 (q1 ^ 2 + r1 ^ 2) (q2 ^ 2 + r2 ^ 2) ≤ 0.41 :=
  wm_mem c.hs c.H1p c.H2p (by nlinarith [c.r1l, c.q1l]) (by nlinarith [c.r1u, c.q1u, c.r1l, c.q1l])
    (by nlinarith [c.r2l, c.q2l]) (by nlinarith [c.r2u, c.q2u, c.r2l, c.q2l])

/-- `N̄ ∈ [0, 0.0016]`. -/
theorem N_mean : (0:ℝ) ≤ wm H1 H2 n1 n2 ∧ wm H1 H2 n1 n2 ≤ 0.0016 :=
  wm_mem c.hs c.H1p c.H2p c.n1l (by linarith [c.n1u]) c.n2l (by linarith [c.n2u])

/-- `|δ| < 0.053` where `δ = Δu` (from the trace). -/
theorem delta_lt : |H2 * (4 + t2 ^ 2) - H1 * (4 + t1 ^ 2)| < 0.053 := by
  have h1 := c.H1b
  have h2 := c.H2b
  apply m_delta H1 H2 (r1 ^ 2 + n1) (r2 ^ 2 + n2) _ h1.1.le h1.2.le h2.1.le h2.2.le
    (by nlinarith [c.r1l, c.n1l]) (by nlinarith [c.r1u, c.n1u, c.r1l])
    (by nlinarith [c.r2l, c.n2l]) (by nlinarith [c.r2u, c.n2u, c.r2l])
  nlinarith [c.tr]

/-- `|ΔN| < 0.002`. -/
theorem dN_lt : |H2 * n2 - H1 * n1| < 0.002 := by
  have h1 := c.H1b
  have h2 := c.H2b
  exact m_dN H1 H2 n1 n2 h1.2.le h2.2.le (by linarith [h1.1]) (by linarith [h2.1]) c.n1l
    (by linarith [c.n1u]) c.n2l (by linarith [c.n2u])

end Cd

end GHUX.Spectral.Peso
