/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralScale

/-!
# What the orders nine, ten and eleven distinguish

Once scale and center are fixed, the coordinates identify βQ and αβQ. The insertions are
separated without assuming them distinct. The order eleven is only needed on the face β = 0.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters

variable {p q : Parameters}

theorem hsquare (h₁ : SameScale p q) : p.h = q.h := congrArg (·^2) h₁.t

theorem hcenter (h₁ : SameScale p q) : p.A = q.A := congrArg (4 + ·) (hsquare h₁)

structure SameCore (p q : Parameters) : Prop where
  scale : SameScale p q
  D : p.D = q.D
  F : p.F = q.F
  I : p.I = q.I
  direct : p.b*p.Q = q.b*q.Q
  mixed : p.v*p.Q = q.v*q.Q

theorem read_core (hp : Box p) (hq : Box q) (hs : 0 < p.s)
    (hd : Prefix p q 10) : SameCore p q := by
  have H := scale_eq hp hq hs fun i hi => hd i (by omega)
  have he := (shifted_iff (by decide : 10 ≤ 13) H.f hq.fpos.ne' (hcenter H)).mp hd
  have hh := hsquare H
  have ha := hcenter H
  have hD : p.D = q.D := by
    have e := he 2 (by decide)
    rw [center,center,H.v] at e
    exact add_right_cancel e
  have hF : p.F = q.F := by
    have e := he 4 (by decide)
    rw [center,center,H.v,hD,hh] at e
    exact add_right_cancel e
  have hI : p.I = q.I := by
    have e := he 6 (by decide)
    rw [center,center,H.v,hD,hF,hh] at e
    exact mul_right_cancel₀ hq.hpos.ne' (sub_right_inj.mp (add_right_cancel e))
  refine ⟨H,hD,hF,hI,?_,?_⟩
  · have e := he 9 (by decide)
    rw [center,center,H.s,hD,hF,hI,hh,ha] at e
    apply mul_right_cancel₀ (show 4*q.h^2 ≠ 0 from (mul_pos (by norm_num) (pow_pos hq.hpos 2)).ne')
    linear_combination -e
  · have e := he 10 le_rfl
    rw [center,center,H.v,hD,hF,hI,hh,H.t] at e
    apply mul_right_cancel₀ (show 4*q.h^2 ≠ 0 from (mul_pos (by norm_num) (pow_pos hq.hpos 2)).ne')
    rw [H.v]
    linear_combination e

theorem read_ab (hp : Box p) (hq : Box q) (H : SameCore p q) :
    p.a = q.a ∧ p.b = q.b := by
  have hd := H.direct
  have hs := H.scale.s
  unfold s at hs
  by_cases h : p.b = 0
  · rw [h,zero_mul,eq_comm] at hd
    have h' := (mul_eq_zero.mp hd).resolve_right (pow_pos hq.qpos 2).ne'
    exact ⟨by linarith only [h,h',hs],h.trans h'.symm⟩
  have hv := H.mixed
  rw [v,v,mul_assoc,mul_assoc,hd] at hv
  have h₀ : q.b*q.Q ≠ 0 := hd ▸ mul_ne_zero h (pow_pos hp.qpos 2).ne'
  have ha := mul_right_cancel₀ h₀ hv
  exact ⟨ha,by linarith only [ha,hs]⟩

private theorem read_Q (hp : Box p) (hq : Box q) (hs : 0 < p.s) (H : SameCore p q)
    (hx : p.b = 0 → p.center 11 = q.center 11) : p.Q = q.Q := by
  have hb := (read_ab hp hq H).2
  by_cases h : p.b = 0
  · have e := hx h
    rw [center,center,← hb,h,zero_mul,zero_mul,add_zero,add_zero,← H.scale.s,
      ← H.D,← H.F,← hsquare H.scale,← hcenter H.scale] at e
    apply mul_right_cancel₀ (show 16*p.s*p.h^2 ≠ 0 from
      (mul_pos (mul_pos (by norm_num) hs) (pow_pos hp.hpos 2)).ne')
    linear_combination -e
  have hd := H.direct
  rw [← hb] at hd
  exact mul_left_cancel₀ h hd

theorem identifiable (hp : Box p) (hq : Box q) (hs : 0 < p.s) (H : SameCore p q)
    (hx : p.b = 0 → p.center 11 = q.center 11) : p = q := by
  obtain ⟨ha,hb⟩ := read_ab hp hq H
  have sq := read_Q hp hq hs H hx
  have hq₁ : p.q = q.q := by
    unfold Q at sq
    nlinarith only [sq,hp.qpos,hq.qpos]
  have hi := H.I
  rw [I,I,P,P,← sq,← hq₁,R,R] at hi
  have hq₂ : 0 < 8-p.Q := by
    have hu := pow_le_pow_left₀ hp.qpos.le hp.q.2 2
    unfold Q
    linarith only [hu]
  have hr : p.r = q.r := by
    apply mul_right_cancel₀ (add_pos (mul_pos hq₂ (add_pos hp.rpos hq.rpos)) hp.qpos).ne'
    linear_combination hi
  have hd := H.D
  rw [D,D,P,P,← sq,← hcenter H.scale,R,R,← hr] at hd
  have hm : p.m = q.m := by
    unfold N at hd
    nlinarith only [hd,hp.m.1,hq.m.1]
  exact Parameters.ext H.scale.f H.scale.t hq₁ hr hm ha hb

theorem signed_eleven (hp : Box p) (hq : Box q) (hs : 0 < p.s)
    (hd : Traces p.physical q.physical 11) : p = q := by
  have h := (traces_iff p q (by decide : 11 ≤ 13)).mp hd
  have H := read_core hp hq hs fun i hi => h i (by omega)
  apply identifiable hp hq hs H
  intro _
  exact (shifted_iff (by decide : 11 ≤ 13) H.scale.f hq.fpos.ne'
    (hcenter H.scale)).mp h 11 le_rfl

theorem signed_ten (hp : Box p) (hq : Box q) (hb : 0 < p.b)
    (hd : Traces p.physical q.physical 10) : p = q := by
  have hs : 0 < p.s := add_pos_of_nonneg_of_pos hp.a.1 hb
  have h := (traces_iff p q (by decide : 10 ≤ 13)).mp hd
  exact identifiable hp hq hs (read_core hp hq hs h) (fun e => (hb.ne' e).elim)

end Parameters
end GHUX.Spectral
