/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeMeasure

/-!
# Reference moments of order 16

The common factor m is removed from each walk without insertions. A bounded polynomial is
obtained, with variation controlled by the geometry.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

open Matrix RingMatrix Point
noncomputable section

def n8p0 (p : Point) : ℝ :=
  p.m^7 +
  3*p.m^5*p.q^2 +
  (3/16)*p.m^5 +
  3*p.m^3*p.q^4 +
  2*p.m^3*p.q^2*p.t^2 +
  (67/8)*p.m^3*p.q^2 +
  2*p.m^3*p.q*p.r +
  (1/8)*p.m^3*p.r^2 +
  (3/256)*p.m^3 +
  p.m*p.q^6 +
  2*p.m*p.q^4*p.t^2 +
  (131/16)*p.m*p.q^4 +
  2*p.m*p.q^3*p.r +
  (33/8)*p.m*p.q^2*p.r^2 +
  p.m*p.q^2*p.t^4 +
  (129/8)*p.m*p.q^2*p.t^2 +
  (4227/256)*p.m*p.q^2 +
  p.m*p.q*p.r^3 +
  2*p.m*p.q*p.r*p.t^2 +
  (33/8)*p.m*p.q*p.r +
  (1/16)*p.m*p.r^4 +
  (1/16)*p.m*p.r^2*p.t^2 +
  (33/128)*p.m*p.r^2 +
  (1/4096)*p.m

def n8p1 (p : Point) : ℝ :=
  (1/4)*p.m^6 +
  (3/4)*p.m^4*p.q^2 +
  2*p.m^4*p.q*p.r +
  (1/4)*p.m^4*p.r^2 +
  (3/64)*p.m^4 +
  (3/4)*p.m^2*p.q^4 +
  4*p.m^2*p.q^3*p.r +
  (1/2)*p.m^2*p.q^2*p.r^2 +
  (1/2)*p.m^2*p.q^2*p.t^2 +
  (67/32)*p.m^2*p.q^2 +
  2*p.m^2*p.q*p.r^3 +
  4*p.m^2*p.q*p.r*p.t^2 +
  (35/4)*p.m^2*p.q*p.r +
  (1/4)*p.m^2*p.r^4 +
  (1/4)*p.m^2*p.r^2*p.t^2 +
  (17/16)*p.m^2*p.r^2 +
  (3/1024)*p.m^2 +
  (1/4)*p.q^6 +
  2*p.q^5*p.r +
  (1/4)*p.q^4*p.r^2 +
  (1/2)*p.q^4*p.t^2 +
  (131/64)*p.q^4 +
  2*p.q^3*p.r^3 +
  6*p.q^3*p.r*p.t^2 +
  (67/4)*p.q^3*p.r +
  (1/4)*p.q^2*p.r^4 +
  (1/2)*p.q^2*p.r^2*p.t^2 +
  (81/16)*p.q^2*p.r^2 +
  (1/4)*p.q^2*p.t^4 +
  (129/32)*p.q^2*p.t^2 +
  (4227/1024)*p.q^2 +
  2*p.q*p.r^5 +
  6*p.q*p.r^3*p.t^2 +
  (67/4)*p.q*p.r^3 +
  6*p.q*p.r*p.t^4 +
  (195/4)*p.q*p.r*p.t^2 +
  (4293/128)*p.q*p.r +
  (1/4)*p.r^6 +
  (1/2)*p.r^4*p.t^2 +
  (131/64)*p.r^4 +
  (1/4)*p.r^2*p.t^4 +
  (129/32)*p.r^2*p.t^2 +
  (4227/1024)*p.r^2 +
  (1/16384)

def n8p2 (p : Point) : ℝ :=
  p.m^6*p.q +
  3*p.m^4*p.q^3 +
  p.m^4*p.q*p.t^2 +
  (67/16)*p.m^4*p.q +
  (1/2)*p.m^4*p.r +
  3*p.m^2*p.q^5 +
  4*p.m^2*p.q^3*p.t^2 +
  (131/8)*p.m^2*p.q^3 +
  3*p.m^2*p.q^2*p.r +
  (33/8)*p.m^2*p.q*p.r^2 +
  p.m^2*p.q*p.t^4 +
  (129/8)*p.m^2*p.q*p.t^2 +
  (4227/256)*p.m^2*p.q +
  (1/2)*p.m^2*p.r^3 +
  p.m^2*p.r*p.t^2 +
  (33/16)*p.m^2*p.r +
  p.q^7 +
  3*p.q^5*p.t^2 +
  (195/16)*p.q^5 +
  (5/2)*p.q^4*p.r +
  (65/8)*p.q^3*p.r^2 +
  3*p.q^3*p.t^4 +
  (161/4)*p.q^3*p.t^2 +
  (12547/256)*p.q^3 +
  (3/2)*p.q^2*p.r^3 +
  (9/2)*p.q^2*p.r*p.t^2 +
  (195/16)*p.q^2*p.r +
  (65/16)*p.q*p.r^4 +
  (129/8)*p.q*p.r^2*p.t^2 +
  (4257/128)*p.q*p.r^2 +
  p.q*p.t^6 +
  (577/16)*p.q*p.t^4 +
  (37121/256)*p.q*p.t^2 +
  (266305/4096)*p.q +
  (1/2)*p.r^5 +
  (3/2)*p.r^3*p.t^2 +
  (65/16)*p.r^3 +
  (3/2)*p.r*p.t^4 +
  (193/16)*p.r*p.t^2 +
  (4161/512)*p.r

def n8p3 (p : Point) : ℝ :=
  (-2)*p.m^4*p.q*p.t +
  (-4)*p.m^2*p.q^3*p.t +
  (-4)*p.m^2*p.q*p.t^3 +
  (-65/4)*p.m^2*p.q*p.t +
  (-1)*p.m^2*p.r*p.t +
  (-2)*p.q^5*p.t +
  (-6)*p.q^3*p.t^3 +
  (-97/4)*p.q^3*p.t +
  (-3)*p.q^2*p.r*p.t +
  (-65/8)*p.q*p.r^2*p.t +
  (-6)*p.q*p.t^5 +
  (-289/4)*p.q*p.t^3 +
  (-12417/128)*p.q*p.t +
  (-1)*p.r^3*p.t +
  (-3)*p.r*p.t^3 +
  (-129/16)*p.r*p.t

def n8p4 (p : Point) : ℝ :=
  4*p.m^2*p.q*p.t^2 +
  4*p.q^3*p.t^2 +
  12*p.q*p.t^4 +
  8*p.q*p.t^3 +
  (193/4)*p.q*p.t^2 +
  p.r*p.t^3 +
  2*p.r*p.t^2

def n8p5 (p : Point) : ℝ :=
  (-4)*p.m^2*p.q*p.t^2 +
  (-1/2)*p.m^2*p.r*p.t^2 +
  (-4)*p.q^3*p.t^2 +
  (-1/2)*p.q^2*p.r*p.t^2 +
  (-4)*p.q*p.r^2*p.t^2 +
  (-12)*p.q*p.t^4 +
  (-8)*p.q*p.t^3 +
  (-193/4)*p.q*p.t^2 +
  (-1/2)*p.r^3*p.t^2 +
  (-1)*p.r*p.t^4 +
  (-193/32)*p.r*p.t^2

def n8p6 (p : Point) : ℝ :=
  2*p.m^4*p.q*p.t +
  (1/4)*p.m^4*p.r*p.t +
  4*p.m^2*p.q^3*p.t +
  (1/2)*p.m^2*p.q^2*p.r*p.t +
  2*p.m^2*p.q*p.r^2*p.t +
  4*p.m^2*p.q*p.t^3 +
  (65/4)*p.m^2*p.q*p.t +
  (1/4)*p.m^2*p.r^3*p.t +
  (1/4)*p.m^2*p.r*p.t^3 +
  (65/32)*p.m^2*p.r*p.t +
  2*p.q^5*p.t +
  (1/4)*p.q^4*p.r*p.t +
  2*p.q^3*p.r^2*p.t +
  6*p.q^3*p.t^3 +
  (97/4)*p.q^3*p.t +
  (1/4)*p.q^2*p.r^3*p.t +
  (1/2)*p.q^2*p.r*p.t^3 +
  (161/32)*p.q^2*p.r*p.t +
  2*p.q*p.r^4*p.t +
  6*p.q*p.r^2*p.t^3 +
  (49/2)*p.q*p.r^2*p.t +
  6*p.q*p.t^5 +
  (289/4)*p.q*p.t^3 +
  (12417/128)*p.q*p.t +
  (1/4)*p.r^5*p.t +
  (1/2)*p.r^3*p.t^3 +
  (97/32)*p.r^3*p.t +
  (1/4)*p.r*p.t^5 +
  (385/64)*p.r*p.t^3 +
  (12417/1024)*p.r*p.t

def unitRow8 (p : Point) : Site → ℝ
  | .inl 0 => n8p0 p
  | .inl 1 => n8p1 p
  | .inl 2 => n8p2 p
  | .inl 3 => n8p3 p
  | .inl 4 => n8p4 p
  | .inl 5 => n8p5 p
  | .inl 6 => n8p6 p
  | _ => 0

set_option maxHeartbeats 3200000 in
theorem rowFactor8 (p : Point) (i : Site) :
    row8 (withoutInsertions p) i = (p.f : ℂ)^8 * p.m * (unitRow8 p i : ℂ) := by
  rcases i with i|i
  all_goals fin_cases i <;>
    simp [row8,withoutInsertions,unitRow8,
      n8p0, n8p1, n8p2, n8p3, n8p4, n8p5, n8p6] <;> ring

set_option maxHeartbeats 3200000 in
theorem knownUnit8 {c : Cost Point} (g : Geometry c) (i : Site) : Known c (fun p => unitRow8 p i) := by
  let kc := Known.const c
  have k0 : Known c n8p0 := ((((((((((((((((((((((((g.mm.pow 7).add (((kc 3).mul (g.mm.pow 5)).mul (g.qq.pow 2))).add ((kc (3/16)).mul (g.mm.pow 5))).add (((kc 3).mul (g.mm.pow 3)).mul (g.qq.pow 4))).add ((((kc 2).mul (g.mm.pow 3)).mul (g.qq.pow 2)).mul (g.tt.pow 2))).add (((kc (67/8)).mul (g.mm.pow 3)).mul (g.qq.pow 2))).add ((((kc 2).mul (g.mm.pow 3)).mul g.qq).mul g.rr)).add (((kc (1/8)).mul (g.mm.pow 3)).mul (g.rr.pow 2))).add ((kc (3/256)).mul (g.mm.pow 3))).add (g.mm.mul (g.qq.pow 6))).add ((((kc 2).mul g.mm).mul (g.qq.pow 4)).mul (g.tt.pow 2))).add (((kc (131/16)).mul g.mm).mul (g.qq.pow 4))).add ((((kc 2).mul g.mm).mul (g.qq.pow 3)).mul g.rr)).add ((((kc (33/8)).mul g.mm).mul (g.qq.pow 2)).mul (g.rr.pow 2))).add ((g.mm.mul (g.qq.pow 2)).mul (g.tt.pow 4))).add ((((kc (129/8)).mul g.mm).mul (g.qq.pow 2)).mul (g.tt.pow 2))).add (((kc (4227/256)).mul g.mm).mul (g.qq.pow 2))).add ((g.mm.mul g.qq).mul (g.rr.pow 3))).add (((((kc 2).mul g.mm).mul g.qq).mul g.rr).mul (g.tt.pow 2))).add ((((kc (33/8)).mul g.mm).mul g.qq).mul g.rr)).add (((kc (1/16)).mul g.mm).mul (g.rr.pow 4))).add ((((kc (1/16)).mul g.mm).mul (g.rr.pow 2)).mul (g.tt.pow 2))).add (((kc (33/128)).mul g.mm).mul (g.rr.pow 2))).add ((kc (1/4096)).mul g.mm))
  have k1 : Known c n8p1 := (((((((((((((((((((((((((((((((((((((((((((((kc (1/4)).mul (g.mm.pow 6)).add (((kc (3/4)).mul (g.mm.pow 4)).mul (g.qq.pow 2))).add ((((kc 2).mul (g.mm.pow 4)).mul g.qq).mul g.rr)).add (((kc (1/4)).mul (g.mm.pow 4)).mul (g.rr.pow 2))).add ((kc (3/64)).mul (g.mm.pow 4))).add (((kc (3/4)).mul (g.mm.pow 2)).mul (g.qq.pow 4))).add ((((kc 4).mul (g.mm.pow 2)).mul (g.qq.pow 3)).mul g.rr)).add ((((kc (1/2)).mul (g.mm.pow 2)).mul (g.qq.pow 2)).mul (g.rr.pow 2))).add ((((kc (1/2)).mul (g.mm.pow 2)).mul (g.qq.pow 2)).mul (g.tt.pow 2))).add (((kc (67/32)).mul (g.mm.pow 2)).mul (g.qq.pow 2))).add ((((kc 2).mul (g.mm.pow 2)).mul g.qq).mul (g.rr.pow 3))).add (((((kc 4).mul (g.mm.pow 2)).mul g.qq).mul g.rr).mul (g.tt.pow 2))).add ((((kc (35/4)).mul (g.mm.pow 2)).mul g.qq).mul g.rr)).add (((kc (1/4)).mul (g.mm.pow 2)).mul (g.rr.pow 4))).add ((((kc (1/4)).mul (g.mm.pow 2)).mul (g.rr.pow 2)).mul (g.tt.pow 2))).add (((kc (17/16)).mul (g.mm.pow 2)).mul (g.rr.pow 2))).add ((kc (3/1024)).mul (g.mm.pow 2))).add ((kc (1/4)).mul (g.qq.pow 6))).add (((kc 2).mul (g.qq.pow 5)).mul g.rr)).add (((kc (1/4)).mul (g.qq.pow 4)).mul (g.rr.pow 2))).add (((kc (1/2)).mul (g.qq.pow 4)).mul (g.tt.pow 2))).add ((kc (131/64)).mul (g.qq.pow 4))).add (((kc 2).mul (g.qq.pow 3)).mul (g.rr.pow 3))).add ((((kc 6).mul (g.qq.pow 3)).mul g.rr).mul (g.tt.pow 2))).add (((kc (67/4)).mul (g.qq.pow 3)).mul g.rr)).add (((kc (1/4)).mul (g.qq.pow 2)).mul (g.rr.pow 4))).add ((((kc (1/2)).mul (g.qq.pow 2)).mul (g.rr.pow 2)).mul (g.tt.pow 2))).add (((kc (81/16)).mul (g.qq.pow 2)).mul (g.rr.pow 2))).add (((kc (1/4)).mul (g.qq.pow 2)).mul (g.tt.pow 4))).add (((kc (129/32)).mul (g.qq.pow 2)).mul (g.tt.pow 2))).add ((kc (4227/1024)).mul (g.qq.pow 2))).add (((kc 2).mul g.qq).mul (g.rr.pow 5))).add ((((kc 6).mul g.qq).mul (g.rr.pow 3)).mul (g.tt.pow 2))).add (((kc (67/4)).mul g.qq).mul (g.rr.pow 3))).add ((((kc 6).mul g.qq).mul g.rr).mul (g.tt.pow 4))).add ((((kc (195/4)).mul g.qq).mul g.rr).mul (g.tt.pow 2))).add (((kc (4293/128)).mul g.qq).mul g.rr)).add ((kc (1/4)).mul (g.rr.pow 6))).add (((kc (1/2)).mul (g.rr.pow 4)).mul (g.tt.pow 2))).add ((kc (131/64)).mul (g.rr.pow 4))).add (((kc (1/4)).mul (g.rr.pow 2)).mul (g.tt.pow 4))).add (((kc (129/32)).mul (g.rr.pow 2)).mul (g.tt.pow 2))).add ((kc (4227/1024)).mul (g.rr.pow 2))).add (kc (1/16384)))
  have k2 : Known c n8p2 := (((((((((((((((((((((((((((((((((((((((((g.mm.pow 6).mul g.qq).add (((kc 3).mul (g.mm.pow 4)).mul (g.qq.pow 3))).add (((g.mm.pow 4).mul g.qq).mul (g.tt.pow 2))).add (((kc (67/16)).mul (g.mm.pow 4)).mul g.qq)).add (((kc (1/2)).mul (g.mm.pow 4)).mul g.rr)).add (((kc 3).mul (g.mm.pow 2)).mul (g.qq.pow 5))).add ((((kc 4).mul (g.mm.pow 2)).mul (g.qq.pow 3)).mul (g.tt.pow 2))).add (((kc (131/8)).mul (g.mm.pow 2)).mul (g.qq.pow 3))).add ((((kc 3).mul (g.mm.pow 2)).mul (g.qq.pow 2)).mul g.rr)).add ((((kc (33/8)).mul (g.mm.pow 2)).mul g.qq).mul (g.rr.pow 2))).add (((g.mm.pow 2).mul g.qq).mul (g.tt.pow 4))).add ((((kc (129/8)).mul (g.mm.pow 2)).mul g.qq).mul (g.tt.pow 2))).add (((kc (4227/256)).mul (g.mm.pow 2)).mul g.qq)).add (((kc (1/2)).mul (g.mm.pow 2)).mul (g.rr.pow 3))).add (((g.mm.pow 2).mul g.rr).mul (g.tt.pow 2))).add (((kc (33/16)).mul (g.mm.pow 2)).mul g.rr)).add (g.qq.pow 7)).add (((kc 3).mul (g.qq.pow 5)).mul (g.tt.pow 2))).add ((kc (195/16)).mul (g.qq.pow 5))).add (((kc (5/2)).mul (g.qq.pow 4)).mul g.rr)).add (((kc (65/8)).mul (g.qq.pow 3)).mul (g.rr.pow 2))).add (((kc 3).mul (g.qq.pow 3)).mul (g.tt.pow 4))).add (((kc (161/4)).mul (g.qq.pow 3)).mul (g.tt.pow 2))).add ((kc (12547/256)).mul (g.qq.pow 3))).add (((kc (3/2)).mul (g.qq.pow 2)).mul (g.rr.pow 3))).add ((((kc (9/2)).mul (g.qq.pow 2)).mul g.rr).mul (g.tt.pow 2))).add (((kc (195/16)).mul (g.qq.pow 2)).mul g.rr)).add (((kc (65/16)).mul g.qq).mul (g.rr.pow 4))).add ((((kc (129/8)).mul g.qq).mul (g.rr.pow 2)).mul (g.tt.pow 2))).add (((kc (4257/128)).mul g.qq).mul (g.rr.pow 2))).add (g.qq.mul (g.tt.pow 6))).add (((kc (577/16)).mul g.qq).mul (g.tt.pow 4))).add (((kc (37121/256)).mul g.qq).mul (g.tt.pow 2))).add ((kc (266305/4096)).mul g.qq)).add ((kc (1/2)).mul (g.rr.pow 5))).add (((kc (3/2)).mul (g.rr.pow 3)).mul (g.tt.pow 2))).add ((kc (65/16)).mul (g.rr.pow 3))).add (((kc (3/2)).mul g.rr).mul (g.tt.pow 4))).add (((kc (193/16)).mul g.rr).mul (g.tt.pow 2))).add ((kc (4161/512)).mul g.rr))
  have k3 : Known c n8p3 := (((((((((((((((((((kc (-2)).mul (g.mm.pow 4)).mul g.qq).mul g.tt).add ((((kc (-4)).mul (g.mm.pow 2)).mul (g.qq.pow 3)).mul g.tt)).add ((((kc (-4)).mul (g.mm.pow 2)).mul g.qq).mul (g.tt.pow 3))).add ((((kc (-65/4)).mul (g.mm.pow 2)).mul g.qq).mul g.tt)).add ((((kc (-1)).mul (g.mm.pow 2)).mul g.rr).mul g.tt)).add (((kc (-2)).mul (g.qq.pow 5)).mul g.tt)).add (((kc (-6)).mul (g.qq.pow 3)).mul (g.tt.pow 3))).add (((kc (-97/4)).mul (g.qq.pow 3)).mul g.tt)).add ((((kc (-3)).mul (g.qq.pow 2)).mul g.rr).mul g.tt)).add ((((kc (-65/8)).mul g.qq).mul (g.rr.pow 2)).mul g.tt)).add (((kc (-6)).mul g.qq).mul (g.tt.pow 5))).add (((kc (-289/4)).mul g.qq).mul (g.tt.pow 3))).add (((kc (-12417/128)).mul g.qq).mul g.tt)).add (((kc (-1)).mul (g.rr.pow 3)).mul g.tt)).add (((kc (-3)).mul g.rr).mul (g.tt.pow 3))).add (((kc (-129/16)).mul g.rr).mul g.tt))
  have k4 : Known c n8p4 := ((((((((((kc 4).mul (g.mm.pow 2)).mul g.qq).mul (g.tt.pow 2)).add (((kc 4).mul (g.qq.pow 3)).mul (g.tt.pow 2))).add (((kc 12).mul g.qq).mul (g.tt.pow 4))).add (((kc 8).mul g.qq).mul (g.tt.pow 3))).add (((kc (193/4)).mul g.qq).mul (g.tt.pow 2))).add (g.rr.mul (g.tt.pow 3))).add (((kc 2).mul g.rr).mul (g.tt.pow 2)))
  have k5 : Known c n8p5 := ((((((((((((((kc (-4)).mul (g.mm.pow 2)).mul g.qq).mul (g.tt.pow 2)).add ((((kc (-1/2)).mul (g.mm.pow 2)).mul g.rr).mul (g.tt.pow 2))).add (((kc (-4)).mul (g.qq.pow 3)).mul (g.tt.pow 2))).add ((((kc (-1/2)).mul (g.qq.pow 2)).mul g.rr).mul (g.tt.pow 2))).add ((((kc (-4)).mul g.qq).mul (g.rr.pow 2)).mul (g.tt.pow 2))).add (((kc (-12)).mul g.qq).mul (g.tt.pow 4))).add (((kc (-8)).mul g.qq).mul (g.tt.pow 3))).add (((kc (-193/4)).mul g.qq).mul (g.tt.pow 2))).add (((kc (-1/2)).mul (g.rr.pow 3)).mul (g.tt.pow 2))).add (((kc (-1)).mul g.rr).mul (g.tt.pow 4))).add (((kc (-193/32)).mul g.rr).mul (g.tt.pow 2)))
  have k6 : Known c n8p6 := (((((((((((((((((((((((((((((((((kc 2).mul (g.mm.pow 4)).mul g.qq).mul g.tt).add ((((kc (1/4)).mul (g.mm.pow 4)).mul g.rr).mul g.tt)).add ((((kc 4).mul (g.mm.pow 2)).mul (g.qq.pow 3)).mul g.tt)).add (((((kc (1/2)).mul (g.mm.pow 2)).mul (g.qq.pow 2)).mul g.rr).mul g.tt)).add (((((kc 2).mul (g.mm.pow 2)).mul g.qq).mul (g.rr.pow 2)).mul g.tt)).add ((((kc 4).mul (g.mm.pow 2)).mul g.qq).mul (g.tt.pow 3))).add ((((kc (65/4)).mul (g.mm.pow 2)).mul g.qq).mul g.tt)).add ((((kc (1/4)).mul (g.mm.pow 2)).mul (g.rr.pow 3)).mul g.tt)).add ((((kc (1/4)).mul (g.mm.pow 2)).mul g.rr).mul (g.tt.pow 3))).add ((((kc (65/32)).mul (g.mm.pow 2)).mul g.rr).mul g.tt)).add (((kc 2).mul (g.qq.pow 5)).mul g.tt)).add ((((kc (1/4)).mul (g.qq.pow 4)).mul g.rr).mul g.tt)).add ((((kc 2).mul (g.qq.pow 3)).mul (g.rr.pow 2)).mul g.tt)).add (((kc 6).mul (g.qq.pow 3)).mul (g.tt.pow 3))).add (((kc (97/4)).mul (g.qq.pow 3)).mul g.tt)).add ((((kc (1/4)).mul (g.qq.pow 2)).mul (g.rr.pow 3)).mul g.tt)).add ((((kc (1/2)).mul (g.qq.pow 2)).mul g.rr).mul (g.tt.pow 3))).add ((((kc (161/32)).mul (g.qq.pow 2)).mul g.rr).mul g.tt)).add ((((kc 2).mul g.qq).mul (g.rr.pow 4)).mul g.tt)).add ((((kc 6).mul g.qq).mul (g.rr.pow 2)).mul (g.tt.pow 3))).add ((((kc (49/2)).mul g.qq).mul (g.rr.pow 2)).mul g.tt)).add (((kc 6).mul g.qq).mul (g.tt.pow 5))).add (((kc (289/4)).mul g.qq).mul (g.tt.pow 3))).add (((kc (12417/128)).mul g.qq).mul g.tt)).add (((kc (1/4)).mul (g.rr.pow 5)).mul g.tt)).add (((kc (1/2)).mul (g.rr.pow 3)).mul (g.tt.pow 3))).add (((kc (97/32)).mul (g.rr.pow 3)).mul g.tt)).add (((kc (1/4)).mul g.rr).mul (g.tt.pow 5))).add (((kc (385/64)).mul g.rr).mul (g.tt.pow 3))).add (((kc (12417/1024)).mul g.rr).mul g.tt))
  rcases i with i|i
  · fin_cases i
    · exact k0
    · exact k1
    · exact k2
    · exact k3
    · exact k4
    · exact k5
    · exact k6
  · fin_cases i
    · exact kc 0
    · exact kc 0
    · exact kc 0
    · exact kc 0
    · exact kc 0
    · exact kc 0
end
end GHUX.Probe
