/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeNormalize

/-!
# Control of coefficients and recovery of the two insertions

The geometric bounds are propagated through the polynomial and rational expressions. Combined with
F7 and F8 they give the control of the three entries of the exterior product without fixing the
geometry.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Point

namespace Geometry

variable {c : Cost Point} (g : Geometry c)
include g

theorem coefficients : Known c A ∧ Known c B ∧ Known c E ∧ Known c core := by
  let kc := Known.const c
  have rq := g.rr.div g.qq (by norm_num : (0 : ℝ)<1/10) fun p => p.hq.1
  have a : Known c A :=
    ((((kc 2).mul ((g.mm.pow 2).add (g.qq.pow 2))).add ((kc 5).mul (g.tt.pow 2))).add
      (kc (193/8))).add rq
  have b : Known c B := ((kc 2).mul g.tt).mul ((kc 8).add rq)
  have e : Known c E := ((a.add ((kc 2).mul (g.tt.pow 2))).add (kc 4)).add (b.mul (kc (1/4)))
      |>.replace fun p => by simp only [E]; ring
  let term0 := ((g.mm.pow 4).mul (g.qq.pow 2))
  let term1 := (((kc (2)).mul (g.mm.pow 2)).mul (g.qq.pow 4))
  let term2 := ((((kc (14)).mul (g.mm.pow 2)).mul (g.qq.pow 2)).mul (g.tt.pow 2))
  let term3 := ((((kc (8)).mul (g.mm.pow 2)).mul (g.qq.pow 2)).mul g.tt)
  let term4 := (((kc (449/8)).mul (g.mm.pow 2)).mul (g.qq.pow 2))
  let term5 := ((((g.mm.pow 2).mul g.qq).mul g.rr).mul g.tt)
  let term6 := ((((kc (2)).mul (g.mm.pow 2)).mul g.qq).mul g.rr)
  let term7 := (g.qq.pow 6)
  let term8 := (((kc (12)).mul (g.qq.pow 4)).mul (g.tt.pow 2))
  let term9 := (((kc (8)).mul (g.qq.pow 4)).mul g.tt)
  let term10 := ((kc (385/8)).mul (g.qq.pow 4))
  let term11 := (((g.qq.pow 3).mul g.rr).mul g.tt)
  let term12 := (((kc (20)).mul (g.qq.pow 2)).mul (g.tt.pow 4))
  let term13 := (((kc (20)).mul (g.qq.pow 2)).mul (g.tt.pow 3))
  let term14 := (((kc (1095/8)).mul (g.qq.pow 2)).mul (g.tt.pow 2))
  let term15 := (((kc (161/2)).mul (g.qq.pow 2)).mul g.tt)
  let term16 := ((((kc (5/2)).mul g.qq).mul g.rr).mul (g.tt.pow 3))
  let term17 := ((((kc (6)).mul g.qq).mul g.rr).mul (g.tt.pow 2))
  let term18 := ((((kc (225/16)).mul g.qq).mul g.rr).mul g.tt)
  let term19 := (((kc (225/8)).mul g.qq).mul g.rr)
  let term20 := (((kc (1/2)).mul (g.rr.pow 2)).mul g.tt)
  let term21 := ((kc (3/4)).mul (g.rr.pow 2))
  let sum0 := term0.add term1
  let sum1 := sum0.add term2
  let sum2 := sum1.add term3
  let sum3 := sum2.add term4
  let sum4 := sum3.add term5
  let sum5 := sum4.add term6
  let sum6 := sum5.add term7
  let sum7 := sum6.add term8
  let sum8 := sum7.add term9
  let sum9 := sum8.add term10
  let sum10 := sum9.add term11
  let sum11 := sum10.add term12
  let sum12 := sum11.add term13
  let sum13 := sum12.add term14
  let sum14 := sum13.add term15
  let sum15 := sum14.add term16
  let sum16 := sum15.add term17
  let sum17 := sum16.add term18
  let sum18 := sum17.add term19
  let sum19 := sum18.add term20
  let sum20 := sum19.add term21
  have u : Known c tailH := sum20
  have v : Known c (fun p => p.q^2) := g.qq.pow 2
  have cap (p : Point) : (1/100 : ℝ) ≤ p.q^2 := by
    nlinarith [p.hq.1,sq_nonneg (p.q-1/10)]
  have w : Known c core :=
    ((((kc (86913/256)).add (u.div v (by norm_num) cap)).sub
        ((kc (65/8)).mul (g.rr.pow 2))).sub
      ((g.rr.pow 3).div g.qq (by norm_num : (0 : ℝ)<1/10) fun p => p.hq.1))
  exact ⟨a,b,e,w⟩

theorem evenReadout (f7 : Known c F7) (f8 : Known c F8) : Varies c joint := by
  obtain ⟨a,b,e,k⟩ := g.coefficients
  have r : Known c res := ((e.mul f7).sub f8).replace (fun p => by rw [F8]; ring)
  exact insertionControl f7 r a k b

end Geometry
end
end GHUX.Probe
