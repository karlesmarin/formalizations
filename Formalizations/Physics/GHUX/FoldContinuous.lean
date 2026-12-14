/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldQuadratic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuity of the secant including the fiber at step zero

Verifies the denominators, the discriminant and the continuity of the two branches needed for the
intermediate value argument.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold.Sec
open Topology Filter Set
noncomputable section

def Eval (z : ℝ × ℝ) : ℝ := target z.1 z.2
def Valid (z : ℝ × ℝ) : Prop :=
  Q z.1 ≠ 0 ∧ 0 < 8*z.2+635 ∧ 0 < gap z.1 z.2 ∧ 0 < disc z.1 z.2

section
variable {z : ℝ × ℝ}

theorem tilt_cont (hx : 0 < 8*z.2+635) :
    ContinuousAt (fun p : ℝ × ℝ => tilt p.2) z := by
  unfold tilt
  fun_prop (disch := exact mul_ne_zero (by norm_num) hx.ne')

theorem quad_cont (hq : Q z.1 ≠ 0) (hx : 0 < 8*z.2+635) :
    ContinuousAt (fun p : ℝ × ℝ => c p.1 p.2) z ∧
    ContinuousAt (fun p : ℝ × ℝ => b p.1 p.2) z ∧
    ContinuousAt (fun p : ℝ × ℝ => a p.1) z := by
  have ht := tilt_cont hx
  have hQ : ContinuousAt (fun p : ℝ × ℝ => Q p.1) z := by unfold Q; fun_prop
  have hR : ContinuousAt (fun p : ℝ × ℝ => R p.1 (tilt p.2)) z := by unfold R; fun_prop
  have hA : ContinuousAt (fun p : ℝ × ℝ => A p.1 (tilt p.2)) z := by unfold A; fun_prop
  have hX : ContinuousAt (fun p : ℝ × ℝ => X p.1 (tilt p.2)) z := by
    unfold X H h
    have h4 : 4*(Q z.1)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hq)
    fun_prop (disch := first | exact h4 | norm_num)
  have hY : ContinuousAt (fun p : ℝ × ℝ => Y p.1) z := by
    unfold Y H h
    fun_prop (disch := exact pow_ne_zero _ hq)
  have hF {u : ℝ × ℝ → ℝ} (hu : ContinuousAt u z) :
      ContinuousAt (fun p => F p.1 (tilt p.2) (u p)) z := by
    unfold F T Δ H h
    fun_prop
  have ha : ContinuousAt (fun p : ℝ × ℝ => a p.1) z := by
    unfold a H h
    fun_prop
  have hc : ContinuousAt (fun p : ℝ × ℝ => c p.1 p.2) z := hF continuousAt_snd
  exact ⟨hc, ((hF (u := fun p => p.2+1) (by fun_prop)).sub hc).sub ha, ha⟩

theorem data_cont (hq : Q z.1 ≠ 0) (hx : 0 < 8*z.2+635) :
    ContinuousAt (fun p : ℝ × ℝ => disc p.1 p.2) z ∧
    ContinuousAt (fun p : ℝ × ℝ => gap p.1 p.2) z := by
  obtain ⟨hc,hb,ha⟩ := quad_cont hq hx
  have hd : ContinuousAt (fun p : ℝ × ℝ => disc p.1 p.2) z := by
    unfold disc
    fun_prop
  exact ⟨hd,hb.neg.add hd.sqrt⟩

theorem U_cont (hz : Valid z) :
    ContinuousAt (fun p : ℝ × ℝ => U p.1 p.2) z := by
  have hc := (quad_cont hz.1 hz.2.1).1
  have hg := (data_cont hz.1 hz.2.1).2
  exact continuousAt_snd.add ((continuousAt_const.mul hc).div hg hz.2.2.1.ne')

theorem V_cont (hz : Valid z) :
    ContinuousAt (fun p : ℝ × ℝ => V p.1 (tilt p.2) (U p.1 p.2)) z := by
  have ht := tilt_cont hz.2.1
  have hu := U_cont hz
  have hq := hz.1
  unfold V Δ X Y H h A R Q
  fun_prop (disch := first | exact pow_ne_zero _ hq | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hq) | norm_num)

theorem eval_cont (hz : Valid z) : ContinuousAt Eval z := by
  have ht := tilt_cont hz.2.1
  have hu := U_cont hz
  have hv := V_cont hz
  have hq := hz.1
  have hw : ContinuousAt (fun p : ℝ × ℝ => Δ p.1 (tilt p.2) (U p.1 p.2)) z := by
    unfold Δ X Y H h A R Q
    fun_prop (disch := first | exact pow_ne_zero _ hq | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hq) | norm_num)
  unfold Eval target G C jstep kstep J K T A R Q H h
  fun_prop

theorem valid_nhds (hx : z.1 = 0) (hy : 0 ≤ z.2) : ∀ᶠ p in 𝓝 z, Valid p := by
  have hq : Q z.1 ≠ 0 := by rw [hx]; norm_num [Q]
  have hu : 0 < 8*z.2+635 := by positivity
  obtain ⟨hd,hg⟩ := data_cont hq hu
  have hQ : ContinuousAt (fun p : ℝ × ℝ => Q p.1) z := by unfold Q; fun_prop
  have hX : ContinuousAt (fun p : ℝ × ℝ => 8*p.2+635) z := by fun_prop
  have dg : 0 < gap z.1 z.2 := by rw [hx]; exact gapzero _ hy
  have dd : 0 < disc z.1 z.2 := by rw [hx]; exact disczero _ hy
  exact (hQ.eventually_ne hq).and ((hX.eventually (lt_mem_nhds hu)).and
    ((hg.eventually (lt_mem_nhds dg)).and (hd.eventually (lt_mem_nhds dd))))

end
end
end GHUX.Fold.Sec
