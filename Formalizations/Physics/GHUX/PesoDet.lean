/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoMeans

/-!
# Determinant of the 2×2 system of `lem:peso` between two points of the box (GHU X, T8)

`det_gt` gathers the margins (`PesoMargins`) with the bounds on means (`PesoMeans`, `PesoBounds`)
to prove `XZ + YW > 0.1` (`cotasactivas.tex`, lines 86-135) for two points `ptOf` of the box
with the same data and `H` of mean one.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

/-- `λ` and `μ` of the appendix on two points. -/
noncomputable def lmA (a b : Pt) : ℝ := lam (mean Pt.u a b) (Kc a b) (mean Pt.R a b) (mean Pt.N a b)
noncomputable def muA (a b : Pt) : ℝ :=
  mu (mean Pt.l a b) (mean Pt.J a b) (lmA a b) (Kc a b) (Tc a b) (mean Pt.R a b) (mean Pt.N a b)

theorem ptOf_g (H t q r n : ℝ) (hH : H ≠ 0) :
    (ptOf H t q r n).g =
      H * (4 + t ^ 2) * (H * q ^ 2 + H * r ^ 2) + H * (H * q * r - H * q ^ 2 * r ^ 2)
        - H * n * (H * r ^ 2) := by
  have hJ := ptOf_J H t q r n hH
  simp only [Pt.g, Pt.P, hJ]
  simp only [ptOf]

theorem ptOf_I (H t q r n : ℝ) (hH : H ≠ 0) :
    (ptOf H t q r n).I = 8 * (H * q ^ 2 + H * r ^ 2) + H * q * r - H * q ^ 2 * r ^ 2 := by
  have hJ := ptOf_J H t q r n hH
  simp only [Pt.I, Pt.P, hJ]
  simp only [ptOf]

theorem ptOf_B (H t q r n : ℝ) :
    (ptOf H t q r n).B = H * (4 + t ^ 2) - (H * q ^ 2 + H * r ^ 2) - H * n - H / 16 := by
  simp only [Pt.B, Pt.P, ptOf]

theorem ptOf_v (H t q r n : ℝ) :
    (ptOf H t q r n).v = 8 * H ^ 2 * t ^ 2 := by
  simp only [Pt.v, ptOf]; ring

theorem row1' {a b : Pt} (h : Pair a b) (hK : 8 + Kc a b ≠ 0) (hD : 8 - mean Pt.u a b ≠ 0)
    (hdg : dif Pt.g a b = dgF (mean Pt.B a b) (dif Pt.u a b) (dif Pt.v a b))
    (hdI : dif Pt.I a b = dIF (mean Pt.v a b) (mean Pt.B a b) (mean Pt.g a b) (mean Pt.I a b)
      (dif Pt.u a b) (dif Pt.v a b)) :
    Xcoef (Acoef (lmA a b) (Kc a b) (mean Pt.P a b) (muA a b) (8 - mean Pt.u a b)) (lmA a b)
        (mean Pt.g a b / mean Pt.v a b) (dif Pt.u a b ^ 2 / mean Pt.v a b) * dif Pt.u a b
      + Ycoef (lmA a b) (mean Pt.B a b) (mean Pt.I a b) (mean Pt.v a b) (muA a b)
        (8 - mean Pt.u a b) * dif Pt.v a b = 0 :=
  row1 h hK hD hdg hdI

namespace Cd
variable {H1 t1 q1 r1 n1 H2 t2 q2 r2 n2 : ℝ} (c : Cd H1 t1 q1 r1 n1 H2 t2 q2 r2 n2)
include c

theorem pair (hz : z0 H1 q1 = z0 H2 q2) :
    Pair (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) := by
  have a1 : (0:ℝ) < q1 := by linarith [c.q1l]
  have b1 : (0:ℝ) < r1 := by linarith [c.r1l]
  have a2 : (0:ℝ) < q2 := by linarith [c.q2l]
  have b2 : (0:ℝ) < r2 := by linarith [c.r2l]
  refine ⟨c.hs, c.H1p, c.H2p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ptOf]; ring
  · simp only [ptOf]; ring
  · simp only [ptOf]; have := c.H1p; positivity
  · simp only [ptOf]; have := c.H2p; positivity
  · simp only [ptOf, z0] at hz ⊢; linear_combination hz
  · simp only [ptOf]; linear_combination c.tr

theorem mb_u : (4.16:ℝ) ≤ mean Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ∧
    mean Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ≤ 5.44 := by
  rw [c.mean_u]; exact c.u_mean

theorem mb_R : (0.04:ℝ) ≤ mean Pt.R (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ∧
    mean Pt.R (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ≤ 0.25 := by
  rw [c.mean_R]; exact c.R_mean

theorem mb_P : (0.05:ℝ) ≤ mean Pt.P (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ∧
    mean Pt.P (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ≤ 0.41 := by
  rw [c.mean_P]; exact c.P_mean

theorem mb_N : (0:ℝ) ≤ mean Pt.N (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ∧
    mean Pt.N (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ≤ 0.0016 := by
  rw [c.mean_N]; exact c.N_mean

theorem mb_l : (0.02:ℝ) ≤ mean Pt.l (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ∧
    mean Pt.l (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ≤ 0.2 := by
  rw [c.mean_l]; exact c.bl

theorem mb_lP : mean Pt.l (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ≤
    mean Pt.P (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) / 2 := by
  rw [c.mean_l, c.mean_P]; exact c.l_le_P

theorem mb_J0 : 0 ≤ mean Pt.J (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) := by
  rw [c.mean_J]; exact c.bJ

theorem mb_Jl : mean Pt.J (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ≤
    mean Pt.l (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) := by
  rw [c.mean_J, c.mean_l]; exact c.J_le_l

theorem mb_NR : mean Pt.N (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ≤
    mean Pt.R (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) := by
  linarith [c.mb_N.2, c.mb_R.1]

theorem lm_bd : (0.52:ℝ) ≤ lmA (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ∧
    lmA (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) < 0.744 := by
  have hK := c.K_T
  exact m_lambda _ _ _ _ c.mb_u.1 c.mb_u.2 hK.1.1 hK.1.2 c.mb_N.1 c.mb_NR c.mb_R.2

theorem mu_bd : -0.076 < muA (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ∧
    muA (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) < 0.26 := by
  have hK := c.K_T
  have hl := c.lm_bd
  exact m_mu _ _ _ _ _ _ _ _ c.mb_J0 c.mb_Jl c.mb_lP c.mb_P.2 hl.1 hl.2 hK.1.1 hK.1.2 hK.2.1 hK.2.2
    c.mb_N.1 c.mb_N.2 c.mb_NR c.mb_R.2

theorem D_bd : (2.56:ℝ) ≤ 8 - mean Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ∧
    8 - mean Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ≤ 3.84 := by
  have := c.mb_u
  constructor <;> linarith [this.1, this.2]

theorem A_bd : 4 * mean Pt.P (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) + 0.21 <
      Acoef (lmA (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        (Kc (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        (mean Pt.P (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        (muA (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        (8 - mean Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)) ∧
    Acoef (lmA (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        (Kc (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        (mean Pt.P (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        (muA (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
        (8 - mean Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2)) < 4.4 := by
  have hK := c.K_T
  have hl := c.lm_bd
  have hm := c.mu_bd
  exact m_A _ _ _ _ _ hl.1 hl.2 hK.1.1 hK.1.2 c.mb_P.2 (by linarith [c.mb_P.1]) hm.1 hm.2 c.D_bd.1

end Cd

end GHUX.Spectral.Peso
