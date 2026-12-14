/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoSys
public import Formalizations.Physics.GHUX.PesoBounds

/-!
# Means of two points `ptOf` and their bounds (GHU X, T8)

The means `mean Pt.X a b` of `a = ptOf H₁ …`, `b = ptOf H₂ …` as weighted means `wm`, and the
numerical bounds on `K, T, λ, μ, D, l̄, J̄` needed by the margins (`cotasactivas.tex`, 86-135).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

theorem wm_mono {H1 H2 x1 x2 y1 y2 : ℝ} (h1 : 0 ≤ H1) (h2 : 0 ≤ H2) (hx1 : x1 ≤ y1)
    (hx2 : x2 ≤ y2) : wm H1 H2 x1 x2 ≤ wm H1 H2 y1 y2 := by
  unfold wm
  nlinarith [mul_nonneg h1 (sub_nonneg.2 hx1), mul_nonneg h2 (sub_nonneg.2 hx2)]

theorem wm_mul_left (H1 H2 k x y : ℝ) : wm H1 H2 (k * x) (k * y) = k * wm H1 H2 x y := by
  unfold wm; ring

theorem wm_add (H1 H2 x1 x2 y1 y2 : ℝ) :
    wm H1 H2 (x1 + y1) (x2 + y2) = wm H1 H2 x1 x2 + wm H1 H2 y1 y2 := by
  unfold wm; ring

theorem wm_sub (H1 H2 x1 x2 y1 y2 : ℝ) :
    wm H1 H2 (x1 - y1) (x2 - y2) = wm H1 H2 x1 x2 - wm H1 H2 y1 y2 := by
  unfold wm; ring

theorem wm_const {H1 H2 : ℝ} (hs : H1 + H2 = 2) (k : ℝ) : wm H1 H2 k k = k := by
  unfold wm; linear_combination (k / 2) * hs

theorem wm_nonneg {H1 H2 x y : ℝ} (h1 : 0 ≤ H1) (h2 : 0 ≤ H2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ wm H1 H2 x y := by
  unfold wm; positivity

namespace Cd
variable {H1 t1 q1 r1 n1 H2 t2 q2 r2 n2 : ℝ} (c : Cd H1 t1 q1 r1 n1 H2 t2 q2 r2 n2)
include c

omit c in
theorem mean_u (_c : Cd H1 t1 q1 r1 n1 H2 t2 q2 r2 n2) :
    mean Pt.u (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) =
    wm H1 H2 (4 + t1 ^ 2) (4 + t2 ^ 2) := by
  simp only [mean, ptOf, wm]

omit c in
theorem mean_R (_c : Cd H1 t1 q1 r1 n1 H2 t2 q2 r2 n2) :
    mean Pt.R (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) =
    wm H1 H2 (r1 ^ 2) (r2 ^ 2) := by
  simp only [mean, ptOf, wm]

omit c in
theorem mean_Q (_c : Cd H1 t1 q1 r1 n1 H2 t2 q2 r2 n2) :
    mean Pt.Q (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) =
    wm H1 H2 (q1 ^ 2) (q2 ^ 2) := by
  simp only [mean, ptOf, wm]

omit c in
theorem mean_P (_c : Cd H1 t1 q1 r1 n1 H2 t2 q2 r2 n2) :
    mean Pt.P (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) =
    wm H1 H2 (q1 ^ 2 + r1 ^ 2) (q2 ^ 2 + r2 ^ 2) := by
  simp only [mean, ptOf, Pt.P, wm]
  ring

omit c in
theorem mean_N (_c : Cd H1 t1 q1 r1 n1 H2 t2 q2 r2 n2) :
    mean Pt.N (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) = wm H1 H2 n1 n2 := by
  simp only [mean, ptOf, wm]

omit c in
theorem mean_l (_c : Cd H1 t1 q1 r1 n1 H2 t2 q2 r2 n2) :
    mean Pt.l (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) =
    wm H1 H2 (q1 * r1) (q2 * r2) := by
  simp only [mean, ptOf, wm]
  ring

theorem mean_J : mean Pt.J (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) =
    wm H1 H2 (q1 ^ 2 * r1 ^ 2) (q2 ^ 2 * r2 ^ 2) := by
  have h1 := c.H1p.ne'
  have h2 := c.H2p.ne'
  simp only [mean, ptOf, Pt.J, wm]
  field_simp

theorem H1n : 0 ≤ H1 := c.H1p.le
theorem H2n : 0 ≤ H2 := c.H2p.le

theorem bQ : (0.01:ℝ) ≤ wm H1 H2 (q1 ^ 2) (q2 ^ 2) ∧ wm H1 H2 (q1 ^ 2) (q2 ^ 2) ≤ 0.16 :=
  wm_mem c.hs c.H1p c.H2p (by nlinarith [c.q1l]) (by nlinarith [c.q1u, c.q1l])
    (by nlinarith [c.q2l]) (by nlinarith [c.q2u, c.q2l])

theorem bl : (0.02:ℝ) ≤ wm H1 H2 (q1 * r1) (q2 * r2) ∧ wm H1 H2 (q1 * r1) (q2 * r2) ≤ 0.2 :=
  wm_mem c.hs c.H1p c.H2p (by nlinarith [c.q1l, c.r1l]) (by nlinarith [c.q1u, c.r1u, c.q1l, c.r1l])
    (by nlinarith [c.q2l, c.r2l]) (by nlinarith [c.q2u, c.r2u, c.q2l, c.r2l])

theorem bJ : 0 ≤ wm H1 H2 (q1 ^ 2 * r1 ^ 2) (q2 ^ 2 * r2 ^ 2) :=
  wm_nonneg c.H1n c.H2n (by positivity) (by positivity)

/-- `Q̄ ≤ 2 l̄`. -/
theorem Q_le_l : wm H1 H2 (q1 ^ 2) (q2 ^ 2) ≤ 2 * wm H1 H2 (q1 * r1) (q2 * r2) := by
  rw [← wm_mul_left]
  exact wm_mono c.H1n c.H2n (by nlinarith [c.q1l, c.r1l, c.q1u]) (by nlinarith [c.q2l, c.r2l, c.q2u])

/-- `R̄ ≤ 5 l̄`. -/
theorem R_le_l : wm H1 H2 (r1 ^ 2) (r2 ^ 2) ≤ 5 * wm H1 H2 (q1 * r1) (q2 * r2) := by
  rw [← wm_mul_left]
  exact wm_mono c.H1n c.H2n (by nlinarith [c.q1l, c.r1l, c.r1u]) (by nlinarith [c.q2l, c.r2l, c.r2u])

/-- `l̄ ≤ P̄/2`. -/
theorem l_le_P : wm H1 H2 (q1 * r1) (q2 * r2) ≤
    wm H1 H2 (q1 ^ 2 + r1 ^ 2) (q2 ^ 2 + r2 ^ 2) / 2 := by
  have : wm H1 H2 (q1 ^ 2 + r1 ^ 2) (q2 ^ 2 + r2 ^ 2) / 2 =
      wm H1 H2 ((1 / 2) * (q1 ^ 2 + r1 ^ 2)) ((1 / 2) * (q2 ^ 2 + r2 ^ 2)) := by
    rw [wm_mul_left]; ring
  rw [this]
  exact wm_mono c.H1n c.H2n (by nlinarith [sq_nonneg (q1 - r1)]) (by nlinarith [sq_nonneg (q2 - r2)])

/-- `J̄ ≤ l̄`. -/
theorem J_le_l : wm H1 H2 (q1 ^ 2 * r1 ^ 2) (q2 ^ 2 * r2 ^ 2) ≤ wm H1 H2 (q1 * r1) (q2 * r2) := by
  have a1 : (0:ℝ) < q1 := by linarith [c.q1l]
  have b1 : (0:ℝ) < r1 := by linarith [c.r1l]
  have a2 : (0:ℝ) < q2 := by linarith [c.q2l]
  have b2 : (0:ℝ) < r2 := by linarith [c.r2l]
  have k1 := mul_pos a1 b1
  have k2 := mul_pos a2 b2
  refine wm_mono c.H1n c.H2n ?_ ?_
  · have : q1 * r1 ≤ 1 := by nlinarith [c.q1u, c.r1u]
    nlinarith
  · have : q2 * r2 ≤ 1 := by nlinarith [c.q2u, c.r2u]
    nlinarith

theorem K_T : (0 < Kc (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ∧
      Kc (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ≤ 1) ∧
    (0 < Tc (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ∧
      Tc (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2) ≤ 5 / 2) := by
  have hl := c.bl
  have hQ := c.bQ
  have hR := c.R_mean
  have := m_KT (mean Pt.Q (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
    (mean Pt.R (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
    (mean Pt.l (ptOf H1 t1 q1 r1 n1) (ptOf H2 t2 q2 r2 n2))
    (by rw [c.mean_Q]; linarith [hQ.1]) (by rw [c.mean_R]; linarith [hR.1])
    (by rw [c.mean_l]; linarith [hl.1]) (by rw [c.mean_l]; linarith [hl.2])
    (by rw [c.mean_Q, c.mean_l]; exact c.Q_le_l) (by rw [c.mean_R, c.mean_l]; exact c.R_le_l)
  exact this

end Cd

end GHUX.Spectral.Peso
