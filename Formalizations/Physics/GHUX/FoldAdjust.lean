/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldRegular

/-!
# Triangular adjustment of the positive insertions

Constructs the second insertion from the sixth moment and the first from the seventh. On the
diagonal it recovers the original parameters.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold
open GHUX.Spectral GHUX.Spectral.Parameters GHUX.Activa
open Topology Filter
noncomputable section

def part (p r : Parameters) (k : ℕ) (g : ℝ) :=
  ((clean p).activeMoment k + factor p k*g - (clean r).activeMoment k) / factor r k
def bb (p r : Parameters) := part p r 6 (p.b^2)
def beta (p r : Parameters) := Real.sqrt (bb p r)
def aa (p r : Parameters) :=
  (part p r 7 (last p) - slope r.q r.r r.m r.t * beta p r ^ 2 - beta p r ^ 4)/4
def alpha (p r : Parameters) := Real.sqrt (aa p r) - beta p r
def lift (p r : Parameters) : Parameters := {r with a := alpha p r, b := beta p r}

theorem factor_ne (p : Parameters) (hp : InteriorPos p) (k : ℕ) : factor p k ≠ 0 := by
  rcases hp with ⟨hf,_,ht,_,hq,_,_,_,hm,_⟩
  have hf' : 0 < p.f := by linarith
  have ht' : 0 < p.t := by linarith
  have hq' : 0 < p.q := by linarith
  unfold factor
  positivity

theorem same_part (p : Parameters) (hp : InteriorPos p) (k : ℕ) (g : ℝ) :
    part p p k g = g := by
  unfold part
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (factor_ne p hp k)]

theorem same_b (p : Parameters) (hp : InteriorPos p) : bb p p = p.b^2 := same_part p hp 6 _
theorem same_beta (p : Parameters) (hp : InteriorPos p) : beta p p = p.b := by
  unfold beta
  rw [same_b p hp, Real.sqrt_sq hp.2.2.2.2.2.2.2.2.2.2.2.2.1.le]

theorem same_a (p : Parameters) (hp : InteriorPos p) : aa p p = (p.a+p.b)^2 := by
  unfold aa
  rw [same_part p hp, same_beta p hp]
  unfold last
  ring

theorem same_lift (p : Parameters) (hp : InteriorPos p) : lift p p = p := by
  have hs : 0 < p.a + p.b := by
    rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,a,_,b,_⟩
    exact add_pos a b
  unfold lift alpha
  rw [same_a p hp, same_beta p hp, Real.sqrt_sq hs.le,add_sub_cancel_right]

theorem read_part (p r : Parameters) (hr : InteriorPos (lift p r)) (k : ℕ) (g : ℝ) :
    (clean p).activeMoment k + factor p k*g =
    (clean r).activeMoment k + factor r k*part p r k g := by
  have h : factor r k ≠ 0 := factor_ne _ hr k
  unfold part
  rw [mul_div_cancel₀ _ h]
  ring

theorem adjust (p r : Parameters) (hp : InteriorPos p) (hr : InteriorPos (lift p r))
    (hb : 0 ≤ bb p r) (ha : 0 ≤ aa p r) :
    p.activeMoment 6 = (lift p r).activeMoment 6 ∧
    p.activeMoment 7 = (lift p r).activeMoment 7 := by
  have eh : (lift p r).b ^ 2 = part p r 6 (p.b^2) := Real.sq_sqrt hb
  have el : last (lift p r) = part p r 7 (last p) := by
    have e : (alpha p r + beta p r)^2 = aa p r := by
      unfold alpha
      rw [sub_add_cancel, Real.sq_sqrt ha]
    change 4*(alpha p r+beta p r)^2+slope r.q r.r r.m r.t*beta p r^2+beta p r^4 = _
    rw [e]
    unfold aa
    ring
  constructor
  · rw [sixth p hp, sixth _ hr,eh]
    exact read_part p r hr 6 _
  · rw [seventh p hp,seventh _ hr,el]
    exact read_part p r hr 7 _

end
end GHUX.Fold
