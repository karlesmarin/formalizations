/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteMargins
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Mean value of `W` along the segment (GHU X, T9, gap H3)

The `Wu, WJ, WH, WV` of `SieteMargins` are the partial derivatives of `W`, and for two points
`W p2 − W p1 = wu Δu + wJ ΔJ + wH ΔH + wV ΔV` with `wX` the value of `∂W/∂X` at a point of the
segment (with `S` fixed).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Siete
noncomputable section

/-- `g(τ) = W` along the segment, with `S` fixed. -/
def Wseg (u1 J1 H1 V1 du dJ dH dV S τ : ℝ) : ℝ :=
  W (u1 + τ * du) (J1 + τ * dJ) (H1 + τ * dH) (V1 + τ * dV) S

theorem Wseg_hasDerivAt (u1 J1 H1 V1 du dJ dH dV S τ : ℝ) :
    HasDerivAt (Wseg u1 J1 H1 V1 du dJ dH dV S)
      (Wu (u1 + τ * du) (J1 + τ * dJ) (H1 + τ * dH) (V1 + τ * dV) S * du +
       WJ (u1 + τ * du) (J1 + τ * dJ) (H1 + τ * dH) (V1 + τ * dV) S * dJ +
       WH (u1 + τ * du) (J1 + τ * dJ) (H1 + τ * dH) (V1 + τ * dV) S * dH +
       WV (u1 + τ * du) (J1 + τ * dJ) (H1 + τ * dH) (V1 + τ * dV) S * dV) τ := by
  have hd : DifferentiableAt ℝ (Wseg u1 J1 H1 V1 du dJ dH dV S) τ := by
    unfold Wseg W; fun_prop
  convert hd.hasDerivAt using 1
  unfold Wseg W Wu WJ WH WV
  simp (disch := fun_prop)
  ring

/-- Mean value with the bounds of the derivatives: if the two endpoints are in the box of the
segment (`0 ≤ u ≤ 6.4`, `0 ≤ J ≤ 2`, `0 ≤ H ≤ 1.16`, `0 ≤ V ≤ 3·10⁻⁹`, `0 ≤ S ≤ .00021`),
there exist `wu, wJ, wH, wV` with `|wu| < 2300`, `|wJ| < 2400`, `|wH| < 1`, `|wV| < 5100` and
`ΔW = wu Δu + wJ ΔJ + wH ΔH + wV ΔV` (gap H3). -/
theorem W_mvt {u1 u2 J1 J2 H1 H2 V1 V2 S : ℝ}
    (hu1 : 0 ≤ u1) (hu1' : u1 ≤ 32 / 5) (hu2 : 0 ≤ u2) (hu2' : u2 ≤ 32 / 5)
    (hJ1 : 0 ≤ J1) (hJ1' : J1 ≤ 2) (hJ2 : 0 ≤ J2) (hJ2' : J2 ≤ 2)
    (hH1 : 0 ≤ H1) (hH1' : H1 ≤ 29 / 25) (hH2 : 0 ≤ H2) (hH2' : H2 ≤ 29 / 25)
    (hV1 : 0 ≤ V1) (hV1' : V1 ≤ 3 / 1000000000) (hV2 : 0 ≤ V2) (hV2' : V2 ≤ 3 / 1000000000)
    (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) :
    ∃ wu wJ wH wV : ℝ, |wu| < 2300 ∧ |wJ| < 2400 ∧ |wH| < 1 ∧ |wV| < 5100 ∧
      W u2 J2 H2 V2 S - W u1 J1 H1 V1 S =
        wu * (u2 - u1) + wJ * (J2 - J1) + wH * (H2 - H1) + wV * (V2 - V1) := by
  set g := Wseg u1 J1 H1 V1 (u2 - u1) (J2 - J1) (H2 - H1) (V2 - V1) S with hg
  have hder := fun τ => Wseg_hasDerivAt u1 J1 H1 V1 (u2 - u1) (J2 - J1) (H2 - H1) (V2 - V1) S τ
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    intro τ _; exact (hder τ).continuousAt.continuousWithinAt
  obtain ⟨θ, hθ, hθe⟩ := exists_hasDerivAt_eq_slope g _ (by norm_num : (0:ℝ) < 1) hcont
    (fun τ _ => hder τ)
  have hg1 : g 1 = W u2 J2 H2 V2 S := by simp [hg, Wseg]
  have hg0 : g 0 = W u1 J1 H1 V1 S := by simp [hg, Wseg]
  rw [hg1, hg0, sub_zero, div_one] at hθe
  obtain ⟨h0, h1⟩ := hθ
  have cv : ∀ a b c d : ℝ, c ≤ a → a ≤ d → c ≤ b → b ≤ d →
      c ≤ a + θ * (b - a) ∧ a + θ * (b - a) ≤ d := by
    intro a b c d h1 h2 h3 h4
    constructor <;> nlinarith
  obtain ⟨a1, a2⟩ := cv u1 u2 0 (32 / 5) hu1 hu1' hu2 hu2'
  obtain ⟨b1, b2⟩ := cv J1 J2 0 2 hJ1 hJ1' hJ2 hJ2'
  obtain ⟨c1, c2⟩ := cv H1 H2 0 (29 / 25) hH1 hH1' hH2 hH2'
  obtain ⟨d1, d2⟩ := cv V1 V2 0 (3 / 1000000000) hV1 hV1' hV2 hV2'
  refine ⟨_, _, _, _, Wu_abs _ _ _ _ _ a1 a2 b1 b2 c1 c2 d1 d2 hS0 hS,
    WJ_abs _ _ _ _ _ a1 a2 b1 b2 c1 c2 d1 d2 hS0 hS,
    WH_abs _ _ _ _ _ a1 a2 b1 b2 c1 c2 d1 d2 hS0 hS,
    WV_abs _ _ _ _ _ a1 a2 b1 b2 c1 c2 d1 d2 hS0 hS, ?_⟩
  linarith

end
end GHUX.Siete
