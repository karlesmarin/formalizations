/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldOpen

/-!
# Physical parameters for the secant

The two branches coincide at step zero and vary continuously. Verifies the strict limits of each
physical coordinate, even for a subbox with minimal mass.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold.Sec
open GHUX.Spectral GHUX.Activa
open Topology Filter Set
noncomputable section

def first (m : ℝ) (z : ℝ × ℝ) : Parameters :=
  ⟨1000, Real.sqrt (U z.1 z.2), 1/8, 1/4, m, 1/10000, 1/200000⟩
def second (m : ℝ) (z : ℝ × ℝ) : Parameters :=
  ⟨1000/Real.sqrt (H z.1), Real.sqrt (V z.1 (tilt z.2) (U z.1 z.2)),
    Q z.1/8, R z.1 (tilt z.2)/4, m*Real.sqrt (H z.1), 1/10000, 1/200000⟩

theorem same (m x : ℝ) : second m (0,x) = first m (0,x) := by
  simp [second,first,H,V,Q,R]

theorem in_first (m x : ℝ) (hm : 0 < m) (hm' : m < 1/25) (hx : x ∈ band) :
    InteriorPos (first m (0,x)) := by
  have hp := (show (0:ℝ) ≤ 1/4 by norm_num).trans hx.1
  have hl := Real.sqrt_nonneg x
  have ht := Real.sq_sqrt hp
  have t1 : 2/5 < Real.sqrt x := by nlinarith [hx.1]
  have t2 : Real.sqrt x < 6/5 := by nlinarith [hx.2]
  simp only [first, InteriorPos, Uzero _ hp]
  exact ⟨by norm_num,by norm_num,t1,t2,by norm_num,by norm_num,by norm_num,
    by norm_num,hm,hm',by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem first_cont (m x : ℝ) (hx : x ∈ band) :
    Regular (first m) (0,x) :=
  ⟨continuousAt_const,(U_cont (at_zero hx)).sqrt,continuousAt_const,
   continuousAt_const,continuousAt_const⟩

theorem second_cont (m x : ℝ) (hx : x ∈ band) :
    Regular (second m) (0,x) := by
  have hz := at_zero hx
  have hs := tilt_cont hz.2.1
  have hh : ContinuousAt (fun z : ℝ × ℝ => H z.1) (0,x) := by unfold H h; fun_prop
  have he : Real.sqrt (H 0) ≠ 0 := by norm_num [H]
  refine ⟨continuousAt_const.div hh.sqrt he,(V_cont hz).sqrt,?_,?_,
    continuousAt_const.mul hh.sqrt⟩
  · simp only [second,Q]
    fun_prop
  · simp only [second,R]
    fun_prop

def Domain (l m : ℝ) (z : ℝ × ℝ) :=
  Ready l (first m z) (second m z) ∧ 0 < H z.1

theorem domain_nhds (l m : ℝ) (hm : 0 < m) (hm' : m < 1/25) (hl : l < m)
    (x : ℝ) (hx : x ∈ band) :
    ∀ᶠ z in 𝓝 ((0:ℝ), x), Domain l m z := by
  have hh : ContinuousAt (fun z : ℝ × ℝ => H z.1) (0,x) := by unfold H h; fun_prop
  exact (ready_nhds (first_cont m x hx) (second_cont m x hx) continuousAt_const
    continuousAt_const (in_first m x hm hm' hx) (same m x) hl).and
    (hh.eventually (lt_mem_nhds (show 0 < H 0 by norm_num [H])))

theorem nsquare (m : ℝ) (z : ℝ × ℝ) (hp : InteriorPos (first m z)) :
    (first m z).t^2 = U z.1 z.2 := by
  have ht := hp.2.2.1
  change 2/5 < Real.sqrt (U z.1 z.2) at ht
  exact Real.sq_sqrt (Real.sqrt_pos.mp ((by norm_num : (0:ℝ)<2/5).trans ht)).le

theorem vsquare (m : ℝ) (z : ℝ × ℝ) (hp : InteriorPos (lift (first m z) (second m z))) :
    (lift (first m z) (second m z)).t^2 = V z.1 (tilt z.2) (U z.1 z.2) := by
  have ht := hp.2.2.1
  change 2/5 < Real.sqrt (V z.1 (tilt z.2) (U z.1 z.2)) at ht
  exact Real.sq_sqrt (Real.sqrt_pos.mp ((by norm_num : (0:ℝ)<2/5).trans ht)).le

end
end GHUX.Fold.Sec
