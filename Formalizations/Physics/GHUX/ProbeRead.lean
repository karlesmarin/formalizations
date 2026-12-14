/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeInverse

/-!
# Recovery of the geometry from crossed data

The data are expressed as the squared active mass, the crossed reading and three moments divided
by the squared first active mass. Continuity with uniform bounds in those coordinates is verified.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Point

def scaleRead (p : Point) := 16 * p.cross^2 / p.mass

theorem massPos (p : Point) : 0 < p.mass := by
  unfold mass H
  exact mul_pos (sq_pos_of_pos p.fp) (sq_pos_of_pos p.hm.1)

theorem scaleRead_eq (p : Point) : scaleRead p = p.H := by
  unfold scaleRead mass cross H
  have hf := p.fp.ne'
  have hm := p.hm.1.ne'
  field_simp
  ring

theorem qRead_eq (p : Point) : (p.g-p.mass)/p.H-1/16 = p.q^2 := by
  rw [g, add_sub_cancel_left]
  unfold H
  rw [mul_div_cancel_left₀ _ (sq_pos_of_pos p.fp).ne']
  ring

theorem geometryRead {c : Cost Point} (hmass : Known c mass) (hcross : Known c scaleRead)
    (hroot : Known c (fun p => p.f*p.m)) (hg : Known c g)
    (h3 : Known c geom3) (h4 : Known c geom4) : Geometry c := by
  have const := Known.const c
  have hh : Known c H := hcross.replace scaleRead_eq
  have hp (p : Point) : (1 : ℝ) ≤ p.H := by
    have e := p.hf.1
    unfold H
    nlinarith [sq_nonneg (p.f-500)]
  have fk := hh.root (show 0 < (500:ℝ) by norm_num) (fun p => p.hf.1) smallF
  have mk : Known c m := (hroot.div fk (by norm_num : (0 : ℝ) < 500) fun p => p.hf.1).replace
    fun p => mul_div_cancel_left₀ _ p.fp.ne'
  have qsq := (((hg.sub hmass).div hh (by norm_num : (0 : ℝ)<1) hp).sub (const (1/16))).replace qRead_eq
  have qk := qsq.root (by norm_num : (0 : ℝ)<1/10) (fun p => p.hq.1) smallQ
  have w0 : Known c W0 := (h3.sub (hg.pow 2)).replace (fun p => by rw [geom3]; ring)
  have w1 : Known c W1 := ((h4.sub (hg.pow 3)).sub (((const 2).mul hg).mul w0)).replace
    (fun p => by rw [geom4]; ring)
  have lower (n : ℕ) (p : Point) : (1/100 : ℝ) ≤ p.H^n*p.q^2 := by
    have a : (1 : ℝ) ≤ p.H^n := one_le_pow₀ (hp p)
    have b : (1/100 : ℝ) ≤ p.q^2 := by nlinarith [p.hq.1,sq_nonneg (p.q - 1/10)]
    simpa using mul_le_mul a b (by norm_num : (0 : ℝ) ≤ 1/100) (by positivity : 0 ≤ p.H^n)
  have u := (w0.div ((hh.pow 2).mul qsq) (by norm_num) (lower 2)).replace
    (b := U) (fun p => by rw [W0, mul_div_cancel_left₀ _ (by have := lower 2 p; positivity)])
  have v := (w1.div ((hh.pow 3).mul qsq) (by norm_num) (lower 3)).replace
    (b := V) (fun p => by rw [W1, mul_div_cancel_left₀ _ (by have := lower 3 p; positivity)])
  exact finishGeometry fk mk qk u v

end
end GHUX.Probe
