/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.UpperBox
public import Formalizations.Physics.GHUX.UpperNewton

/-!
# T7. First monic division

The third, fifth and seventh coefficients admit polynomial quotients bounded by the first. The
triangular identities recover U, K, A and V without accumulating additional losses in ε.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion.Upper
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

def r3 (p : Parameters) := p.data 2 + p.U
def r5 (p : Parameters) := p.data 4 + p.U * r3 p + p.K
def r7 (p : Parameters) := p.data 6 + p.U * r5 p + p.K * r3 p + p.K * p.shifted

theorem bd3 : Bd r3 := (data_rate 2 (by decide)).bd.add bd_U
theorem bd5 : Bd r5 := (((data_rate 4 (by decide)).bd.add (bd_U.mul bd3))).add bd_K
theorem bd7 : Bd r7 :=
  (((data_rate 6 (by decide)).bd.add (bd_U.mul bd5)).add (bd_K.mul bd3)).add
    (bd_K.mul bd_shifted)

theorem factor3 (p : Parameters) : p.data 3 = p.data 1 * r3 p := p.read3
theorem factor5 (p : Parameters) : p.data 5 = p.data 1 * r5 p := by
  rw [p.read5,factor3,r5]
  ring
theorem factor7 (p : Parameters) : p.data 7 = p.data 1 * r7 p := by
  rw [p.read7,factor3,factor5,r7]
  ring

theorem normalize {x : Obs} {n : ℕ} (hn : n ≤ 13) (hb : Bd x)
    (h : ∀ p : Parameters, p.data n = p.data 1 * x p) : Rate 1 x := by
  refine (data_rate n hn).extract (j := 1) (data_rate 1 (by decide)) hb (fun p _ => h p)
    (c := 500) (by norm_num) ?_
  intro e p q hp
  rw [pow_one,p.read1,abs_neg,S,abs_of_pos (mul_pos hp.bp.fpos hp.left.pos)]
  exact mul_le_mul hp.bp.f.1 hp.sp hp.ep.le hp.bp.fpos.le

theorem rate3 : Rate 1 r3 := normalize (by decide : 3 ≤ 13) bd3 factor3
theorem rate5 : Rate 1 r5 := normalize (by decide : 5 ≤ 13) bd5 factor5
theorem rate7 : Rate 1 r7 := normalize (by decide : 7 ≤ 13) bd7 factor7

theorem data1 (n : ℕ) (hn : n ≤ 13) : Rate 1 (fun p => p.data n) :=
  (data_rate n hn).up (by decide)

theorem rate_S : Rate 1 Parameters.S := by
  apply (data1 1 (by decide)).neg.congr
  intro p _
  rw [p.read1,neg_neg]

theorem rate_U : Rate 1 Parameters.U := by
  apply (rate3.sub (data1 2 (by decide))).congr
  intro p _
  unfold r3
  ring

theorem rate_K : Rate 1 Parameters.K := by
  apply ((rate5.sub (data1 4 (by decide))).sub (rate_U.mul rate3)).congr
  intro p _
  unfold r5
  ring

theorem rate_shifted : Rate 1 Parameters.shifted := by
  refine (((rate7.sub (data1 6 (by decide))).sub (rate_U.mul rate5)).sub (rate_K.mul rate3)).recover
    rate_K bd_shifted ?_ (by norm_num : (0:ℝ) < 1) (fun _ hp => hp.K)
  intro p _
  unfold r7
  ring

theorem rate_V : Rate 1 Parameters.V := by
  apply (rate_shifted.sub rate_U).congr
  intro p _
  unfold U
  ring

end
end GHUX.Condicion.Upper
