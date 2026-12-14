/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldSecant

/-!
# Fifth moment, difference without singularity

The difference between the rescaled polynomials is the step of the secant by a function that is
regular near step zero. There is no division by two coinciding parameters.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold.Sec
noncomputable section

def jstep (d s u : ℝ) :=
  (16*Δ d s u + s*(R d s+1))*A d s+(T u+1)*(4+s)+64*(Q d*Δ d s u+u)
def kstep (d s u : ℝ) :=
  32*(4+s)+2*(Q d*16*Δ d s u+T u)
def G (d s u : ℝ) :=
  jstep d s u * (J (Q d) (R d s) (V d s u) + J 1 1 u) +
  Δ d s u * (K (Q d) (R d s) (V d s u))^2 +
  u * kstep d s u * (K (Q d) (R d s) (V d s u) + K 1 1 u) +
  4096*(Q d*Δ d s u+u)*(Q d*V d s u+u) +
  1024*(Δ d s u*A d s^2+u*(4+s)*(A d s+5)) -
  h d*(H d+1)*(H d^2+1)*C 1 1 u

theorem jdiff (d s u : ℝ) :
    J (Q d) (R d s) (V d s u) - J 1 1 u = d*jstep d s u := by
  unfold J jstep T V A Q R
  ring

theorem kdiff (d s u : ℝ) :
    K (Q d) (R d s) (V d s u) - K 1 1 u = d*kstep d s u := by
  unfold K kstep T V Q R
  ring

theorem Cdiff (d s u : ℝ) :
    C (Q d) (R d s) (V d s u) - H d^4*C 1 1 u = d*G d s u := by
  have js := jdiff d s u
  have ks := kdiff d s u
  have hs : H d-1=d*h d := by unfold H; ring
  have hu : V d s u-u=d*Δ d s u := by unfold V; ring
  have ha : A d s-5=d*(4+s) := by unfold A R Q; ring
  have hw : Q d*V d s u-u=d*(Q d*Δ d s u+u) := by unfold V Q; ring
  unfold G C
  rw [show (4:ℝ)*1+1=5 by norm_num]
  change _ + 1024*V d s u*A d s^2 - _ = _
  linear_combination
    (J (Q d) (R d s) (V d s u)+J 1 1 u)*js +
    (K (Q d) (R d s) (V d s u)^2+1024*A d s^2)*hu +
    u*(K (Q d) (R d s) (V d s u)+K 1 1 u)*ks +
    4096*(Q d*V d s u+u)*hw +
    1024*u*(A d s+5)*ha -
    (H d+1)*(H d^2+1)*(J 1 1 u ^ 2 + u * K 1 1 u ^ 2 + 4096*(1*u)^2+1024*u*5^2)*hs

theorem match₂ (d s u : ℝ) (hg : G d s u = 0) :
    C (Q d) (R d s) (V d s u) = H d^4*C 1 1 u := by
  apply sub_eq_zero.mp
  rw [Cdiff, hg, mul_zero]

end
end GHUX.Fold.Sec
