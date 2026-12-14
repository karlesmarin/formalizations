/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.UpperInsertions

/-!
# T7. Last coordinates and margin of the inverse

The strict margin L₀/s > 2.3 is verified. Subtracting the increasing equations in m² at two
points avoids any new division by s or m. The lower bounds of q and r allow the positive roots to
be recovered.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion.Upper
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

def ls (p : Parameters) := 8 - p.A - ar p * total p + hs p

theorem ls_eq (p : Parameters) (hp : Good p) :
    ls p = 8 - p.A - p.R - ar p * p.N := by
  unfold ls total P hs
  linear_combination -p.R * hp.normal

theorem ls_lower (p : Parameters) (hp : Good p) : 23/10 < ls p := by
  rw [ls_eq p hp,A]
  have h : ar p ≤ 1 := by linarith [hp.normal,hp.brpos]
  have hn : 0 ≤ p.N := sq_nonneg _
  have hx : ar p * p.N ≤ 1 * (1/625) := mul_le_mul h hp.N hn (by norm_num)
  linarith [hp.box.hbound,hp.R]

theorem rate_ls : Rate 3 ls :=
  (((Rate.const 3 8).sub (rate_A.up (by decide))).sub
    (rate_ar.mul (rate_total.up (by decide)))).add rate_hs

theorem balance (p : Parameters) (hp : Good p) :
    base p = ar p * p.N^2 + ls p * p.N := by
  rw [ls_eq p hp,base]
  ring

theorem rate_N : Rate 3 Parameters.N := by
  have h := (rate_base.up (by decide : 1 ≤ 3)).diff
  have hu := (h.sub (rate_ar.diff.right (bd_N.pow 2))).sub (rate_ls.diff.right bd_N)
  refine ⟨bd_N,hu.loss (j := 0) (by norm_num : (0:ℝ) < 23/10) ?_⟩
  intro e p q hp
  have hn : 0 ≤ p.N + q.N := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hl : 23/10 ≤ |ar p * (p.N+q.N) + ls p| := by
    refine le_trans ?_ (le_abs_self _)
    exact le_add_of_nonneg_of_le (mul_nonneg hp.left.arpos hn) (ls_lower p hp.left).le
  rw [pow_zero,mul_one]
  refine (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans_eq ?_
  rw [← abs_mul,balance p hp.left,balance q hp.right]
  congr 1
  ring

theorem rate_P : Rate 3 Parameters.P := by
  apply ((rate_total.up (by decide : 1 ≤ 3)).sub rate_N).congr
  intro p _
  unfold total
  ring

theorem rate_Q : Rate 3 Parameters.Q := by
  apply (rate_hs.add (rate_br.mul rate_P)).congr
  intro p hp
  unfold hs P
  linear_combination p.Q * hp.normal

theorem rate_R : Rate 3 Parameters.R := by
  apply (rate_P.sub rate_Q).congr
  intro p _
  unfold P
  ring

theorem rate_q : Rate 3 Parameters.q :=
  rate_Q.root bd_q (by norm_num : (0:ℝ) < 1/10) (fun _ hp => hp.box.q.1)

theorem rate_r : Rate 3 Parameters.r :=
  rate_R.root bd_r (by norm_num : (0:ℝ) < 1/5) (fun _ hp => hp.box.r.1)

end
end GHUX.Condicion.Upper
