/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteMVT

/-!
# Chain rules for `W` and `Yf` (GHU X, T9, gap H4(c))

Derivatives along a curve of the functions `W` and `Yf` of `th:siete`, by the chain rule on their
differentiable arguments.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Siete
noncomputable section

/-- `∂W/∂S`. -/
def WS (u J H V S : ℝ) : ℝ := 16*H*S^3*V - 32*H*S*V^2 + 40*H*S*V*u + 32*J*S^3 - 64*J*S*V + 80*J*S*u + 8*S^7/9 - 6*S^5*V + 6*S^5*u + 12*S^3*V^2 - 28*S^3*V*u + 12*S^3*u^2 - 20*S*V^3/3 + 28*S*V^2*u - 30*S*V*u^2 + 20*S*u^3/3

theorem W_deriv {u J H V S : ℝ → ℝ} (hu : DifferentiableAt ℝ u 0) (hJ : DifferentiableAt ℝ J 0)
    (hH : DifferentiableAt ℝ H 0) (hV : DifferentiableAt ℝ V 0) (hS : DifferentiableAt ℝ S 0) :
    deriv (fun τ => W (u τ) (J τ) (H τ) (V τ) (S τ)) 0 =
      Wu (u 0) (J 0) (H 0) (V 0) (S 0) * deriv u 0 + WJ (u 0) (J 0) (H 0) (V 0) (S 0) * deriv J 0 +
      WH (u 0) (J 0) (H 0) (V 0) (S 0) * deriv H 0 + WV (u 0) (J 0) (H 0) (V 0) (S 0) * deriv V 0 +
      WS (u 0) (J 0) (H 0) (V 0) (S 0) * deriv S 0 := by
  unfold W Wu WJ WH WV WS
  simp (disch := fun_prop)
  ring

theorem Yf_deriv {u R J H V S : ℝ → ℝ} (hu : DifferentiableAt ℝ u 0) (hR : DifferentiableAt ℝ R 0)
    (hJ : DifferentiableAt ℝ J 0) (hH : DifferentiableAt ℝ H 0) (hV : DifferentiableAt ℝ V 0)
    (hS : DifferentiableAt ℝ S 0) :
    deriv (fun τ => Yf (u τ) (R τ) (J τ) (H τ) (V τ) (S τ)) 0 =
      2 * (5 * u 0 + R 0) / 5 * (5 * deriv u 0 + deriv R 0) + 8 * R 0 * deriv R 0 / 5 +
        40 * deriv J 0 + 2 * S 0 ^ 2 * deriv u 0 + 2 * u 0 * (2 * S 0 * deriv S 0) +
        (8 * deriv H 0 - 4 * deriv u 0 - 2 * (2 * S 0 * deriv S 0)) * V 0 +
        (8 * H 0 - 4 * u 0 - 2 * S 0 ^ 2) * deriv V 0 + 2 * V 0 * deriv V 0 := by
  unfold Yf
  simp (disch := fun_prop)
  ring

end
end GHUX.Siete
