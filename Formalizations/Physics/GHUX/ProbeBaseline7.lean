/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeMeasure

/-!
# Reference moments of order 14

The common factor m is removed from each walk without insertions. A bounded polynomial is
obtained, with variation controlled by the geometry.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

open Matrix RingMatrix Point
noncomputable section

def n7p7 (p : Point) : ℝ :=
  p.m^6 +
  3*p.m^4*p.q^2 +
  (3/16)*p.m^4 +
  3*p.m^2*p.q^4 +
  2*p.m^2*p.q^2*p.t^2 +
  (67/8)*p.m^2*p.q^2 +
  2*p.m^2*p.q*p.r +
  (1/8)*p.m^2*p.r^2 +
  (3/256)*p.m^2 +
  p.q^6 +
  2*p.q^4*p.t^2 +
  (131/16)*p.q^4 +
  2*p.q^3*p.r +
  (33/8)*p.q^2*p.r^2 +
  p.q^2*p.t^4 +
  (129/8)*p.q^2*p.t^2 +
  (4227/256)*p.q^2 +
  p.q*p.r^3 +
  2*p.q*p.r*p.t^2 +
  (33/8)*p.q*p.r +
  (1/16)*p.r^4 +
  (1/16)*p.r^2*p.t^2 +
  (33/128)*p.r^2 +
  (1/4096)

def n7p8 (p : Point) : ℝ :=
  2*p.m^4*p.q +
  (1/4)*p.m^4*p.r +
  4*p.m^2*p.q^3 +
  (1/2)*p.m^2*p.q^2*p.r +
  2*p.m^2*p.q*p.r^2 +
  4*p.m^2*p.q*p.t^2 +
  (33/4)*p.m^2*p.q +
  (1/4)*p.m^2*p.r^3 +
  (1/4)*p.m^2*p.r*p.t^2 +
  (33/32)*p.m^2*p.r +
  2*p.q^5 +
  (1/4)*p.q^4*p.r +
  2*p.q^3*p.r^2 +
  6*p.q^3*p.t^2 +
  (65/4)*p.q^3 +
  (1/4)*p.q^2*p.r^3 +
  (1/2)*p.q^2*p.r*p.t^2 +
  (129/32)*p.q^2*p.r +
  2*p.q*p.r^4 +
  6*p.q*p.r^2*p.t^2 +
  (33/2)*p.q*p.r^2 +
  6*p.q*p.t^4 +
  (193/4)*p.q*p.t^2 +
  (4161/128)*p.q +
  (1/4)*p.r^5 +
  (1/2)*p.r^3*p.t^2 +
  (65/32)*p.r^3 +
  (1/4)*p.r*p.t^4 +
  (257/64)*p.r*p.t^2 +
  (4161/1024)*p.r

def n7p9 (p : Point) : ℝ :=
  (-1)*p.m^4*p.q*p.t +
  (-2)*p.m^2*p.q^3*p.t +
  (-1)*p.m^2*p.q*p.t^3 +
  (-65/8)*p.m^2*p.q*p.t +
  (-1/2)*p.m^2*p.r*p.t +
  (-1)*p.q^5*p.t +
  (-2)*p.q^3*p.t^3 +
  (-97/8)*p.q^3*p.t +
  (-3/2)*p.q^2*p.r*p.t +
  (-65/16)*p.q*p.r^2*p.t +
  (-1)*p.q*p.t^5 +
  (-385/16)*p.q*p.t^3 +
  (-12417/256)*p.q*p.t +
  (-1/2)*p.r^3*p.t +
  (-1)*p.r*p.t^3 +
  (-129/32)*p.r*p.t

def n7p10 (p : Point) : ℝ :=
  2*p.m^2*p.q*p.t^2 +
  2*p.q^3*p.t^2 +
  4*p.q*p.t^4 +
  (193/8)*p.q*p.t^2 +
  p.r*p.t^2

def n7p11 (p : Point) : ℝ :=
  (-4)*p.q*p.t^3 +
  (-8)*p.q*p.t^2 +
  (-1)*p.r*p.t^2

def n7p12 (p : Point) : ℝ :=
  4*p.m^2*p.q*p.t +
  (1/2)*p.m^2*p.r*p.t +
  4*p.q^3*p.t +
  (1/2)*p.q^2*p.r*p.t +
  4*p.q*p.r^2*p.t +
  12*p.q*p.t^3 +
  (129/4)*p.q*p.t +
  (1/2)*p.r^3*p.t +
  p.r*p.t^3 +
  (129/32)*p.r*p.t

def unitRow7 (p : Point) : Site → ℝ
  | .inr 0 => n7p7 p
  | .inr 1 => n7p8 p
  | .inr 2 => n7p9 p
  | .inr 3 => n7p10 p
  | .inr 4 => n7p11 p
  | .inr 5 => n7p12 p
  | _ => 0

set_option maxHeartbeats 3200000 in
theorem rowFactor7 (p : Point) (i : Site) :
    row7 (withoutInsertions p) i = (p.f : ℂ)^7 * p.m * (unitRow7 p i : ℂ) := by
  rcases i with i|i
  all_goals fin_cases i <;>
    simp [row7,withoutInsertions,unitRow7,
      n7p7, n7p8, n7p9, n7p10, n7p11, n7p12] <;> ring

set_option maxHeartbeats 3200000 in
theorem knownUnit7 {c : Cost Point} (g : Geometry c) (i : Site) : Known c (fun p => unitRow7 p i) := by
  let kc := Known.const c
  have k7 : Known c n7p7 := ((((((((((((((((((((((((g.mm.pow 6).add (((kc 3).mul (g.mm.pow 4)).mul (g.qq.pow 2))).add ((kc (3/16)).mul (g.mm.pow 4))).add (((kc 3).mul (g.mm.pow 2)).mul (g.qq.pow 4))).add ((((kc 2).mul (g.mm.pow 2)).mul (g.qq.pow 2)).mul (g.tt.pow 2))).add (((kc (67/8)).mul (g.mm.pow 2)).mul (g.qq.pow 2))).add ((((kc 2).mul (g.mm.pow 2)).mul g.qq).mul g.rr)).add (((kc (1/8)).mul (g.mm.pow 2)).mul (g.rr.pow 2))).add ((kc (3/256)).mul (g.mm.pow 2))).add (g.qq.pow 6)).add (((kc 2).mul (g.qq.pow 4)).mul (g.tt.pow 2))).add ((kc (131/16)).mul (g.qq.pow 4))).add (((kc 2).mul (g.qq.pow 3)).mul g.rr)).add (((kc (33/8)).mul (g.qq.pow 2)).mul (g.rr.pow 2))).add ((g.qq.pow 2).mul (g.tt.pow 4))).add (((kc (129/8)).mul (g.qq.pow 2)).mul (g.tt.pow 2))).add ((kc (4227/256)).mul (g.qq.pow 2))).add (g.qq.mul (g.rr.pow 3))).add ((((kc 2).mul g.qq).mul g.rr).mul (g.tt.pow 2))).add (((kc (33/8)).mul g.qq).mul g.rr)).add ((kc (1/16)).mul (g.rr.pow 4))).add (((kc (1/16)).mul (g.rr.pow 2)).mul (g.tt.pow 2))).add ((kc (33/128)).mul (g.rr.pow 2))).add (kc (1/4096)))
  have k8 : Known c n7p8 := ((((((((((((((((((((((((((((((((kc 2).mul (g.mm.pow 4)).mul g.qq).add (((kc (1/4)).mul (g.mm.pow 4)).mul g.rr)).add (((kc 4).mul (g.mm.pow 2)).mul (g.qq.pow 3))).add ((((kc (1/2)).mul (g.mm.pow 2)).mul (g.qq.pow 2)).mul g.rr)).add ((((kc 2).mul (g.mm.pow 2)).mul g.qq).mul (g.rr.pow 2))).add ((((kc 4).mul (g.mm.pow 2)).mul g.qq).mul (g.tt.pow 2))).add (((kc (33/4)).mul (g.mm.pow 2)).mul g.qq)).add (((kc (1/4)).mul (g.mm.pow 2)).mul (g.rr.pow 3))).add ((((kc (1/4)).mul (g.mm.pow 2)).mul g.rr).mul (g.tt.pow 2))).add (((kc (33/32)).mul (g.mm.pow 2)).mul g.rr)).add ((kc 2).mul (g.qq.pow 5))).add (((kc (1/4)).mul (g.qq.pow 4)).mul g.rr)).add (((kc 2).mul (g.qq.pow 3)).mul (g.rr.pow 2))).add (((kc 6).mul (g.qq.pow 3)).mul (g.tt.pow 2))).add ((kc (65/4)).mul (g.qq.pow 3))).add (((kc (1/4)).mul (g.qq.pow 2)).mul (g.rr.pow 3))).add ((((kc (1/2)).mul (g.qq.pow 2)).mul g.rr).mul (g.tt.pow 2))).add (((kc (129/32)).mul (g.qq.pow 2)).mul g.rr)).add (((kc 2).mul g.qq).mul (g.rr.pow 4))).add ((((kc 6).mul g.qq).mul (g.rr.pow 2)).mul (g.tt.pow 2))).add (((kc (33/2)).mul g.qq).mul (g.rr.pow 2))).add (((kc 6).mul g.qq).mul (g.tt.pow 4))).add (((kc (193/4)).mul g.qq).mul (g.tt.pow 2))).add ((kc (4161/128)).mul g.qq)).add ((kc (1/4)).mul (g.rr.pow 5))).add (((kc (1/2)).mul (g.rr.pow 3)).mul (g.tt.pow 2))).add ((kc (65/32)).mul (g.rr.pow 3))).add (((kc (1/4)).mul g.rr).mul (g.tt.pow 4))).add (((kc (257/64)).mul g.rr).mul (g.tt.pow 2))).add ((kc (4161/1024)).mul g.rr))
  have k9 : Known c n7p9 := (((((((((((((((((((kc (-1)).mul (g.mm.pow 4)).mul g.qq).mul g.tt).add ((((kc (-2)).mul (g.mm.pow 2)).mul (g.qq.pow 3)).mul g.tt)).add ((((kc (-1)).mul (g.mm.pow 2)).mul g.qq).mul (g.tt.pow 3))).add ((((kc (-65/8)).mul (g.mm.pow 2)).mul g.qq).mul g.tt)).add ((((kc (-1/2)).mul (g.mm.pow 2)).mul g.rr).mul g.tt)).add (((kc (-1)).mul (g.qq.pow 5)).mul g.tt)).add (((kc (-2)).mul (g.qq.pow 3)).mul (g.tt.pow 3))).add (((kc (-97/8)).mul (g.qq.pow 3)).mul g.tt)).add ((((kc (-3/2)).mul (g.qq.pow 2)).mul g.rr).mul g.tt)).add ((((kc (-65/16)).mul g.qq).mul (g.rr.pow 2)).mul g.tt)).add (((kc (-1)).mul g.qq).mul (g.tt.pow 5))).add (((kc (-385/16)).mul g.qq).mul (g.tt.pow 3))).add (((kc (-12417/256)).mul g.qq).mul g.tt)).add (((kc (-1/2)).mul (g.rr.pow 3)).mul g.tt)).add (((kc (-1)).mul g.rr).mul (g.tt.pow 3))).add (((kc (-129/32)).mul g.rr).mul g.tt))
  have k10 : Known c n7p10 := ((((((((kc 2).mul (g.mm.pow 2)).mul g.qq).mul (g.tt.pow 2)).add (((kc 2).mul (g.qq.pow 3)).mul (g.tt.pow 2))).add (((kc 4).mul g.qq).mul (g.tt.pow 4))).add (((kc (193/8)).mul g.qq).mul (g.tt.pow 2))).add (g.rr.mul (g.tt.pow 2)))
  have k11 : Known c n7p11 := (((((kc (-4)).mul g.qq).mul (g.tt.pow 3)).add (((kc (-8)).mul g.qq).mul (g.tt.pow 2))).add (((kc (-1)).mul g.rr).mul (g.tt.pow 2)))
  have k12 : Known c n7p12 := (((((((((((((kc 4).mul (g.mm.pow 2)).mul g.qq).mul g.tt).add ((((kc (1/2)).mul (g.mm.pow 2)).mul g.rr).mul g.tt)).add (((kc 4).mul (g.qq.pow 3)).mul g.tt)).add ((((kc (1/2)).mul (g.qq.pow 2)).mul g.rr).mul g.tt)).add ((((kc 4).mul g.qq).mul (g.rr.pow 2)).mul g.tt)).add (((kc 12).mul g.qq).mul (g.tt.pow 3))).add (((kc (129/4)).mul g.qq).mul g.tt)).add (((kc (1/2)).mul (g.rr.pow 3)).mul g.tt)).add (g.rr.mul (g.tt.pow 3))).add (((kc (129/32)).mul g.rr).mul g.tt))
  rcases i with i|i
  · fin_cases i
    · exact kc 0
    · exact kc 0
    · exact kc 0
    · exact kc 0
    · exact kc 0
    · exact kc 0
    · exact kc 0
  · fin_cases i
    · exact k7
    · exact k8
    · exact k9
    · exact k10
    · exact k11
    · exact k12
end
end GHUX.Probe
