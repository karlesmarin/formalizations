/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.UpperCenter

/-!
# T7. Recovery of the portal from orders nine to eleven

C, I, B and d are recovered directly from the centered coefficients. Order ten determines vQ and
hence β²Q. Order eleven determines 4H + βI. No identity divides by β.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion.Upper
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

def total (p : Parameters) := p.N + p.P
def base (p : Parameters) := p.N * (8 - p.A - p.R)

theorem rate_D : Rate 1 Parameters.D := by
  apply ((rate_center 2 (by decide)).sub rate_v).congr
  intro p _
  rw [center]
  ring

theorem rate_F : Rate 1 Parameters.F := by
  apply ((rate_center 4 (by decide)).sub (rate_v.mul (rate_D.add rate_h))).congr
  intro p _
  rw [center]
  ring

theorem rate_I : Rate 1 Parameters.I := by
  have main := (rate_v.mul (((rate_D.mul rate_h).add rate_F).add ((Rate.const 1 8).mul rate_h)))
  refine ((main.sub (((Rate.const 1 20).mul rate_D).mul rate_h)).sub
    (rate_center 6 (by decide))).recover rate_h bd_I ?_ (by norm_num : (0:ℝ) < 4/25)
      (fun _ hp => hp.h)
  intro p _
  rw [center]
  ring

theorem rate_total : Rate 1 total := by
  apply ((rate_A.sub (Rate.const 1 (1/16))).sub rate_D).congr
  intro p _
  unfold total D
  ring

theorem rate_base : Rate 1 base := by
  apply ((((((Rate.const 1 8).sub rate_A).mul rate_total).sub rate_F).sub
    ((Rate.const 1 20).mul rate_h)).sub rate_I).congr
  intro p _
  unfold base total F I P
  ring

def d (p : Parameters) := p.b * p.Q
def w (p : Parameters) := p.v * p.Q
def second (p : Parameters) := p.b^2 * p.Q
def H (p : Parameters) := p.a * p.Q - p.b * p.R
def J (p : Parameters) := 4 * H p + p.b * p.I

theorem rate_weight : Rate 1 (fun p => 4*p.h^2) := (Rate.const 1 4).mul (rate_h.pow 2)

theorem weight_lower (p : Parameters) (hp : Good p) : 1/10 ≤ 4*p.h^2 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/25) hp.h 2
  linarith

theorem rate_d : Rate 1 d := by
  let c := Rate.const 1
  have main := ((((((c 12).mul rate_D).mul rate_h).mul rate_A).add
    (((c 4).mul rate_F).mul rate_h)).add ((rate_I.mul rate_h).mul rate_A)).add
      ((c 64).mul (rate_h.pow 2))
  refine ((rate_s.mul main).sub (rate_center 9 (by decide))).recover rate_weight (bd_b.mul bd_Q)
    ?_ (by norm_num : (0:ℝ) < 1/10) weight_lower
  intro p _
  rw [center,d]
  ring

theorem rate_w : Rate 1 w := by
  let c := Rate.const 1
  have h2 := rate_h.pow 2
  have main := ((((c 80).mul rate_D).mul h2).add (((c 8).mul rate_I).mul h2)).sub
    ((c 64).mul (rate_t.pow 5))
  have subpart := ((((((c (-8)).mul rate_D).mul h2).sub (((c 4).mul rate_F).mul rate_h)).sub
    (rate_I.mul h2)).sub ((c 64).mul h2))
  refine (((rate_center 10 (by decide)).sub main).sub (rate_v.mul subpart)).recover
    rate_weight (bd_v.mul bd_Q) ?_ (by norm_num : (0:ℝ) < 1/10) weight_lower
  intro p _
  rw [center,w]
  ring

theorem rate_second : Rate 1 second := by
  apply ((rate_s.mul rate_d).sub rate_w).congr
  intro p _
  unfold second d w s v
  ring

theorem bd_H : Bd H := (bd_a.mul bd_Q).sub (bd_b.mul bd_R)
theorem bd_J : Bd J := ((Bd.const 4).mul bd_H).add (bd_b.mul bd_I)

theorem rate_J : Rate 1 J := by
  let c := Rate.const 1
  have h2 := rate_h.pow 2
  have main := ((((c (-16)).mul rate_D).mul h2).add
    ((((c 4).mul rate_F).mul rate_h).mul rate_A)).add ((((c 64).mul h2).mul rate_A))
  refine (((rate_s.mul main).sub (rate_center 11 (by decide))).sub
    (rate_weight.mul (rate_A.mul rate_d))).recover rate_weight bd_J ?_
      (by norm_num : (0:ℝ) < 1/10) weight_lower
  intro p _
  rw [center]
  unfold J H d s A
  ring

end
end GHUX.Condicion.Upper
