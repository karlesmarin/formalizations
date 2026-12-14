/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.UpperDivision

/-!
# T7. Stable choice of the scale

The small root is identified by means of the positive root of the discriminant. The quantitative
margins of the box give the bounds of f, t, s and v with a single power of ε in the denominator.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion.Upper
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

/-- If the distance between the roots is at least one, the small root is recovered without using a
constant that depends on the two parameters. -/
theorem smaller {x a b : Obs} {k : ℕ} (hx : Bd x) (ha : Rate k a) (hb : Rate k b)
    (heq : ∀ p, Good p → x p ^ 2 - a p*x p + b p = 0)
    (hsep : ∀ p, Good p → 1 ≤ a p - 2*x p) : Rate k x := by
  have hd : Rate k (fun p => (a p - 2*x p)^2) := by
    apply ((ha.pow 2).sub ((Rate.const k 4).mul hb)).congr
    intro p hp
    linear_combination -4 * heq p hp
  have h := hd.root (ha.bd.sub ((Bd.const 2).mul hx)) (by norm_num : (0:ℝ) < 1) hsep
  apply ((ha.sub h).mul (Rate.const k (1/2))).congr
  intro p _
  ring

theorem rate_Y : Rate 1 Parameters.Y := by
  refine smaller bd_Y (rate_shifted.sub ((Rate.const 1 (1/2)).mul rate_V))
    ((Rate.const 1 (1/2)).mul rate_K) ?_ ?_
  · intro p _
    unfold K shifted Y A
    ring
  · intro p hp
    linarith [hp.sep]

theorem rate_f2 : Rate 1 (fun p => p.f^2) := by
  apply ((rate_shifted.sub rate_Y).mul (Rate.const 1 (1/4))).congr
  intro p _
  unfold shifted Y A
  ring

theorem rate_f : Rate 1 Parameters.f :=
  rate_f2.root bd_f (by norm_num : (0:ℝ) < 500) (fun _ hp => hp.box.f.1)

theorem rate_h : Rate 1 Parameters.h :=
  rate_Y.recover rate_f2 bd_h (fun _ _ => rfl) (by norm_num : (0:ℝ) < 1) (fun _ hp => hp.f2)

theorem rate_t : Rate 1 Parameters.t :=
  rate_h.root bd_t (by norm_num : (0:ℝ) < 2/5) (fun _ hp => hp.box.t.1)

theorem rate_A : Rate 1 Parameters.A := (Rate.const 1 4).add rate_h

theorem rate_s : Rate 1 Parameters.s :=
  rate_S.recover rate_f bd_s (fun _ _ => rfl) (by norm_num : (0:ℝ) < 500) (fun _ hp => hp.box.f.1)

theorem rate_v : Rate 1 Parameters.v :=
  rate_V.recover rate_f2 bd_v (fun _ _ => rfl) (by norm_num : (0:ℝ) < 1) (fun _ hp => hp.f2)

end
end GHUX.Condicion.Upper
