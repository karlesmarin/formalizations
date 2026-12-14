/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDet2

/-!
# `XZ + YW > 0.1` and vanishing of `δ, ω` between two points of the box (GHU X, T8)

Assembly of `cotasactivas.tex`, lines 108-141: with the same data, `δ = ω = 0`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

/-- Pointwise positivity facts for the points of the box. -/
theorem ptOf_nn (H t q r n : ℝ) (hH : 0 < H) (_ht : (2/5:ℝ) ≤ t) (hq1 : (1/10:ℝ) ≤ q)
    (hq2 : q ≤ 2/5) (hr1 : (1/5:ℝ) ≤ r) (hr2 : r ≤ 1/2) (hn : 0 ≤ n) (hn' : n ≤ 1/625) :
    0 ≤ (ptOf H t q r n).Q ∧ 0 ≤ (ptOf H t q r n).R ∧ 0 ≤ (ptOf H t q r n).N ∧
    0 ≤ (ptOf H t q r n).P ∧ 0 ≤ (ptOf H t q r n).g ∧ 0 ≤ (ptOf H t q r n).I ∧
    0 ≤ (ptOf H t q r n).l - (ptOf H t q r n).J := by
  have hq : 0 < q := by linarith
  have hr : 0 < r := by linarith
  have hqr : q * r ≤ 1 / 5 := by nlinarith
  have hqr0 : 0 < q * r := mul_pos hq hr
  have hJ := ptOf_J H t q r n hH.ne'
  have hl : (ptOf H t q r n).l - (ptOf H t q r n).J = H * (q * r * (1 - q * r)) := by
    rw [hJ]; simp only [ptOf]; ring
  have hl0 : 0 ≤ H * (q * r * (1 - q * r)) := by
    have : 0 ≤ 1 - q * r := by linarith
    positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ptOf]; positivity
  · simp only [ptOf]; positivity
  · simp only [ptOf]; positivity
  · simp only [Pt.P, ptOf]; positivity
  · rw [ptOf_g H t q r n hH.ne']
    have e : H * (4 + t ^ 2) * (H * q ^ 2 + H * r ^ 2) + H * (H * q * r - H * q ^ 2 * r ^ 2)
        - H * n * (H * r ^ 2) = H ^ 2 * ((4 + t ^ 2) * (q ^ 2 + r ^ 2) + q * r * (1 - q * r)
          - n * r ^ 2) := by ring
    rw [e]
    have h1 : (0.2:ℝ) ≤ (4 + t ^ 2) * (q ^ 2 + r ^ 2) := by nlinarith
    have h2 : 0 ≤ q * r * (1 - q * r) := by
      have : 0 ≤ 1 - q * r := by linarith
      positivity
    have h3 : n * r ^ 2 ≤ 0.01 := by nlinarith
    have : 0 ≤ (4 + t ^ 2) * (q ^ 2 + r ^ 2) + q * r * (1 - q * r) - n * r ^ 2 := by linarith
    positivity
  · rw [ptOf_I H t q r n hH.ne']
    have e : 8 * (H * q ^ 2 + H * r ^ 2) + H * q * r - H * q ^ 2 * r ^ 2
        = 8 * (H * q ^ 2 + H * r ^ 2) + H * (q * r * (1 - q * r)) := by ring
    rw [e]; positivity
  · rw [hl]; exact hl0

namespace Cd
variable {H1 t1 q1 r1 n1 H2 t2 q2 r2 n2 : ℝ} (c : Cd H1 t1 q1 r1 n1 H2 t2 q2 r2 n2)
include c

theorem nn1 : 0 ≤ (ptOf H1 t1 q1 r1 n1).Q ∧ 0 ≤ (ptOf H1 t1 q1 r1 n1).R ∧
    0 ≤ (ptOf H1 t1 q1 r1 n1).N ∧ 0 ≤ (ptOf H1 t1 q1 r1 n1).P ∧ 0 ≤ (ptOf H1 t1 q1 r1 n1).g ∧
    0 ≤ (ptOf H1 t1 q1 r1 n1).I ∧
    0 ≤ (ptOf H1 t1 q1 r1 n1).l - (ptOf H1 t1 q1 r1 n1).J :=
  ptOf_nn _ _ _ _ _ c.H1p c.t1l c.q1l c.q1u c.r1l c.r1u c.n1l c.n1u

theorem nn2 : 0 ≤ (ptOf H2 t2 q2 r2 n2).Q ∧ 0 ≤ (ptOf H2 t2 q2 r2 n2).R ∧
    0 ≤ (ptOf H2 t2 q2 r2 n2).N ∧ 0 ≤ (ptOf H2 t2 q2 r2 n2).P ∧ 0 ≤ (ptOf H2 t2 q2 r2 n2).g ∧
    0 ≤ (ptOf H2 t2 q2 r2 n2).I ∧
    0 ≤ (ptOf H2 t2 q2 r2 n2).l - (ptOf H2 t2 q2 r2 n2).J :=
  ptOf_nn _ _ _ _ _ c.H2p c.t2l c.q2l c.q2u c.r2l c.r2u c.n2l c.n2u

end Cd

end GHUX.Spectral.Peso
