/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldDiff

/-!
# Branch of the quadratic and sign change

The rationalized formula is continuous where the denominator does not vanish. The signs are
checked exactly at rational endpoints, without rounding the supposed fold.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold.Sec
noncomputable section

def tilt (x : ℝ) :=
  -(256*x^2+3616*x+14575)/(10*(8*x+635))
def a (d : ℝ) := 64*H d ^ 2 * (Y d-h d)
def c (d x : ℝ) := F d (tilt x) x
def b (d x : ℝ) := F d (tilt x) (x+1)-c d x-a d
def disc (d x : ℝ) := b d x ^ 2 - 4*a d*c d x
def gap (d x : ℝ) := -b d x+Real.sqrt (disc d x)
def U (d x : ℝ) := x+2*c d x/gap d x
def target (d x : ℝ) := G d (tilt x) (U d x)

set_option maxHeartbeats 600000 in
theorem expand (d x y : ℝ) :
    F d (tilt x) (x+y) = a d*y^2+b d x*y+c d x := by
  unfold b c a F Δ T
  ring

theorem solve (d x : ℝ) (hd : 0 ≤ disc d x) (hg : gap d x ≠ 0) :
    F d (tilt x) (U d x) = 0 := by
  have hh : gap d x ^ 2 + 2*b d x*gap d x + 4*a d*c d x = 0 := by
    have e := Real.sq_sqrt hd
    unfold gap
    unfold disc at *
    linear_combination e
  unfold U
  rw [expand]
  field_simp
  linear_combination c d x * hh

theorem Fzero (s x : ℝ) :
    F 0 s x = -2*(80*s*x+6350*s+256*x^2+3616*x+14575)/5 := by
  unfold F Δ T X Y H h A Q R
  ring

theorem czero (x : ℝ) (hx : 0 ≤ x) : c 0 x = 0 := by
  unfold c
  rw [Fzero]
  unfold tilt
  have h : 0 < 8*x+635 := by positivity
  field_simp
  ring

theorem bzero (x : ℝ) (hx : 0 ≤ x) : b 0 x < 0 := by
  have he : b 0 x = -2*(80*tilt x+512*x+3616)/5 := by
    unfold b c
    rw [Fzero,Fzero]
    unfold a Y Q H h
    ring
  rw [he]
  have h : 0 < 8*x+635 := by positivity
  unfold tilt
  field_simp
  nlinarith [sq_nonneg x]

theorem disczero (x : ℝ) (hx : 0 ≤ x) : 0 < disc 0 x := by
  unfold disc
  rw [czero x hx,mul_zero,sub_zero]
  exact sq_pos_of_ne_zero (bzero x hx).ne

theorem gapzero (x : ℝ) (hx : 0 ≤ x) : 0 < gap 0 x :=
  add_pos_of_pos_of_nonneg (neg_pos.mpr (bzero x hx)) (Real.sqrt_nonneg _)

theorem Uzero (x : ℝ) (hx : 0 ≤ x) : U 0 x = x := by
  unfold U
  rw [czero x hx,mul_zero,zero_div,add_zero]

theorem sign_left : 0 < target 0 (1/4) := by
  unfold target
  rw [Uzero _ (by norm_num)]
  norm_num [G,C,jstep,kstep,J,K,V,T,Δ,X,Y,A,Q,R,H,h,tilt]

theorem sign_right : target 0 1 < 0 := by
  unfold target
  rw [Uzero _ (by norm_num)]
  norm_num [G,C,jstep,kstep,J,K,V,T,Δ,X,Y,A,Q,R,H,h,tilt]

end
end GHUX.Fold.Sec
