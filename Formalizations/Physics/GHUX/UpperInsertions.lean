/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.UpperPortal

/-!
# T7. Identification of the two insertions without individual singularity

In the quadratic for β/s the separation is at least one. The coefficients contain d/s and
(v + 200e)/s². The second division gives order three even if α or β is zero. H/s is also
obtained.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion.Upper
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

def ar (p : Parameters) := p.a / p.s
def br (p : Parameters) := p.b / p.s
def ds (p : Parameters) := br p * p.Q
def bs (p : Parameters) := br p * (ar p + 200 * ds p)

variable {p : Parameters}

namespace Good

theorem sa (hp : Good p) : p.s * ar p = p.a :=
  mul_div_cancel₀ _ hp.pos.ne'

theorem sb (hp : Good p) : p.s * br p = p.b :=
  mul_div_cancel₀ _ hp.pos.ne'

theorem normal (hp : Good p) : ar p + br p = 1 := by
  apply mul_left_cancel₀ hp.pos.ne'
  rw [mul_add,hp.sa,hp.sb,mul_one]
  rfl

theorem arpos (hp : Good p) : 0 ≤ ar p := div_nonneg hp.box.a.1 hp.pos.le
theorem brpos (hp : Good p) : 0 ≤ br p := div_nonneg hp.box.b.1 hp.pos.le

end Good

theorem bd_ar : Bd ar := by
  refine ⟨1,by norm_num,fun p hp => ?_⟩
  rw [abs_of_nonneg hp.arpos]
  linarith [hp.normal,hp.brpos]

theorem bd_br : Bd br := by
  refine ⟨1,by norm_num,fun p hp => ?_⟩
  rw [abs_of_nonneg hp.brpos]
  linarith [hp.normal,hp.arpos]

theorem by_s {k : ℕ} {x y : Obs} (hx : Rate k x) (hk : 1 ≤ k)
    (hy : Bd y) (h : ∀ p : Parameters, Good p → x p = p.s * y p) : Rate (k+1) y := by
  refine hx.extract (rate_s.up hk) hy h (by norm_num : (0:ℝ) < 1) ?_
  intro e p q hp
  rw [one_mul,pow_one,abs_of_pos hp.left.pos]
  exact hp.sp

theorem rate_ds : Rate 2 ds := by
  refine by_s rate_d le_rfl (bd_br.mul bd_Q) ?_
  intro p hp
  rw [ds,← mul_assoc,hp.sb,d]

theorem rate_bs : Rate 3 bs := by
  have hb : Bd bs := bd_br.mul (bd_ar.add ((Bd.const 200).mul (bd_br.mul bd_Q)))
  refine (rate_v.add ((Rate.const 1 200).mul rate_second)).extract (j := 2)
    (rate_s.pow 2) hb ?_ (by norm_num : (0:ℝ) < 1) ?_
  · intro p hp
    unfold bs ds v second
    rw [← hp.sa,← hp.sb]
    ring
  · intro e p q hp
    rw [one_mul,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hp.ep.le hp.sp 2

theorem rate_br : Rate 3 br := by
  refine smaller bd_br
    ((Rate.const 3 1).add ((Rate.const 3 200).mul (rate_ds.up (by decide)))) rate_bs ?_ ?_
  · intro p hp
    unfold bs
    linear_combination br p * hp.normal
  · intro p hp
    unfold ds
    nlinarith [mul_nonneg hp.brpos (sub_nonneg.mpr hp.Q)]

theorem rate_ar : Rate 3 ar := by
  apply ((Rate.const 3 1).sub rate_br).congr
  intro p hp
  linarith [hp.normal]

theorem rate_a : Rate 3 Parameters.a :=
  ((rate_s.up (by decide : 1 ≤ 3)).mul rate_ar).congr (fun _ hp => hp.sa)

theorem rate_b : Rate 3 Parameters.b :=
  ((rate_s.up (by decide : 1 ≤ 3)).mul rate_br).congr (fun _ hp => hp.sb)

def hs (p : Parameters) := ar p * p.Q - br p * p.R

theorem rate_hs : Rate 3 hs := by
  have bh : Bd hs := (bd_ar.mul bd_Q).sub (bd_br.mul bd_R)
  have bj := ((Bd.const 4).mul bh).add (bd_br.mul bd_I)
  have hj : Rate 2 (fun p => 4 * hs p + br p * p.I) := by
    refine by_s rate_J le_rfl bj ?_
    intro p hp
    unfold J H hs
    rw [← hp.sa,← hp.sb]
    ring
  apply (((hj.up (by decide : 2 ≤ 3)).sub (rate_br.mul (rate_I.up (by decide)))).mul
    (Rate.const 3 (1/4))).congr
  intro p _
  ring

end
end GHUX.Condicion.Upper
