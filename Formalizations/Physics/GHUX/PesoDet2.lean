/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDet

/-!
# Bounds on `ω` and `ΔH` between two points of the box (GHU X, T8)

`cotasactivas.tex`, lines 86-105: `|δ| < 0.053`, `|ΔN| < 0.002`, `|ω| < 0.16`, `|ΔH| < 0.03`,
`v ≥ 1.28`, `v ≤ 8(u-4)+0.001`, `e < 0.0022`, from `Pair`, `Cd` and the formula for `Δg`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

theorem lem_H28 (dH δ ω D : ℝ) (hD : (2.56:ℝ) ≤ D) (h : dH * D = δ - ω / 8) :
    2.56 * |dH| ≤ |δ| + |ω| / 8 := by
  have hD0 : 0 < D := by linarith
  have e : |dH| * D = |δ - ω / 8| := by
    have := congrArg abs h
    rwa [abs_mul, abs_of_pos hD0] at this
  have h2 : |δ - ω / 8| ≤ |δ| + |ω| / 8 := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le δ, neg_abs_le ω, le_abs_self δ, le_abs_self ω]
  nlinarith [abs_nonneg dH]

namespace Cd
variable {H1 t1 q1 r1 n1 H2 t2 q2 r2 n2 : ℝ} (c : Cd H1 t1 q1 r1 n1 H2 t2 q2 r2 n2)
include c

theorem hδ : |dif Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)| < 0.053 := by
  simpa only [dif, ptOf] using c.delta_lt

theorem hdN : |dif Pt.N (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)| < 0.002 := by
  simpa only [dif, ptOf] using c.dN_lt

theorem hB_mean : mean Pt.B (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) =
    mean Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
      - mean Pt.P (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
      - mean Pt.N (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) - 1 / 16 := by
  simp only [mean, Pt.B, Pt.P, ptOf]; linarith [c.hs]

theorem v_low : (1.28:ℝ) ≤ mean Pt.v (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) := by
  have e : mean Pt.v (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) =
      (8 * H1 ^ 2 * t1 ^ 2 + 8 * H2 ^ 2 * t2 ^ 2) / 2 := by
    simp only [mean, ptOf_v]
  rw [e]
  exact m_vlow H1 H2 (t1 ^ 2) (t2 ^ 2) c.hs (by nlinarith [c.t1l]) (by nlinarith [c.t2l])

theorem v_eq : mean Pt.v (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) =
    8 * (mean Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) - 4)
      + 2 * dif Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
        * dif Pt.H (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
      - 8 * (dif Pt.H (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)) ^ 2 := by
  have := v_mean H1 H2 (H1 * (4 + t1 ^ 2)) (H2 * (4 + t2 ^ 2)) c.hs
  simp only [mean, dif, ptOf, Pt.v]
  linarith [this]

/-- `5ω/2 = c₁δ + c₂ΔN + c₃ΔH` (cotasactivas.tex, lines 93-94). -/
theorem omega_eq (hP : Pair (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
    (hdg : dif Pt.g (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) =
      dgF (mean Pt.B (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        (dif Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        (dif Pt.v (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))) :
    5 / 2 * dif Pt.v (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) =
      (4 * mean Pt.P (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) + 5 / 16
          + 5 * Kc (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        * dif Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
      + (mean Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
          + Kc (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
          + mean Pt.R (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
          - mean Pt.N (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        * dif Pt.N (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
      + ((mean Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
          + Tc (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)) / 16
          - mean Pt.l (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        * dif Pt.H (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) := by
  have E := hdg.symm.trans hP.dg_geo
  have hdN' := hP.dN_eq
  have hB := c.hB_mean
  unfold dgF at E
  linear_combination (-1) * E
    - (mean Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
          + Kc (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
          + mean Pt.R (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)
          - mean Pt.N (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)) * hdN'
    - 5 * dif Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) * hB

/-- `|ω| < 0.16` and `|ΔH| < 0.03`. -/
theorem omega_bd (hP : Pair (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
    (hdg : dif Pt.g (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) =
      dgF (mean Pt.B (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        (dif Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        (dif Pt.v (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))) :
    |dif Pt.v (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)| < 0.16 ∧
      |dif Pt.H (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)| < 0.03 := by
  have hK := c.K_T
  have hu := c.mb_u
  have hR := c.mb_R
  have hPm := c.mb_P
  have hN := c.mb_N
  have hl := c.mb_l
  have hH28 : 2.56 * |dif Pt.H (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)| ≤
      |dif Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)|
        + |dif Pt.v (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)| / 8 :=
    lem_H28 _ _ _ _ c.D_bd.1 hP.dH_eq
  have hω := c.omega_eq hP hdg
  have hω' := m_omega _ _ _ _ _ _ _
    (by linarith [hK.1.1, hPm.1])
    (by linarith [hK.1.2, hPm.2])
    (by linarith [hu.1, hK.1.1, hR.1, hN.2, hN.1])
    (by linarith [hu.2, hK.1.2, hR.2, hN.1])
    (by
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2, hK.2.1, hK.2.2, hl.1, hl.2])
    c.hδ c.hdN hH28 hω
  exact ⟨hω', m_dH _ _ _ c.hδ hω' hH28⟩

end Cd

end GHUX.Spectral.Peso
