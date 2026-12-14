/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldContinuous

/-!
# From the secant to an exact coincidence

The tube lemma preserves any local condition along the compact band. The intermediate value
theorem makes the last residue vanish for a strictly positive step.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold.Sec
open Topology Filter Set
noncomputable section

def band := Icc (1/4:ℝ) 1

theorem uniform_band {P : ℝ × ℝ → Prop}
    (hP : ∀ x ∈ band, ∀ᶠ z in 𝓝 ((0:ℝ), x), P z) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ x ∈ band, P (d,x) := by
  let W := interior {z | P z}
  have hw : ({0} : Set ℝ) ×ˢ band ⊆ W := by
    rintro ⟨d,x⟩ ⟨hd,hx⟩
    change d = 0 at hd
    subst d
    exact mem_interior_iff_mem_nhds.mpr (hP x hx)
  obtain ⟨s,t,ho,_,hs,ht,hu⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hw
  filter_upwards [ho.mem_nhds (hs (mem_singleton (0:ℝ)))] with d hd x hx
  exact interior_subset (hu (show (d,x) ∈ s ×ˢ t from ⟨hd,ht hx⟩))

theorem at_zero {x : ℝ} (hx : x ∈ band) : Valid (0,x) :=
  (valid_nhds (z := (0,x)) rfl (le_trans (by norm_num) hx.1)).self_of_nhds

theorem fixed_right {x : ℝ} (hx : x ∈ band) :
    ContinuousAt (fun d => target d x) (0:ℝ) :=
  (eval_cont (at_zero hx)).comp (f := fun d : ℝ => (d,x)) (by fun_prop)

theorem cross {P : ℝ × ℝ → Prop}
    (hP : ∀ x ∈ band, ∀ᶠ z in 𝓝 ((0:ℝ), x), P z) :
    ∃ d x : ℝ, 0 < d ∧ x ∈ band ∧ P (d,x) ∧ Valid (d,x) ∧
       F d (tilt x) (U d x) = 0 ∧ target d x = 0 := by
  have h : (1/4:ℝ) ≤ 1 := by norm_num
  have hv : ∀ᶠ d in 𝓝 (0:ℝ), ∀ x ∈ band, Valid (d,x) := by
    apply uniform_band
    intro x hx
    exact valid_nhds rfl ((by norm_num : (0:ℝ) ≤ 1/4).trans hx.1)
  have hl : ∀ᶠ d in 𝓝 (0:ℝ), 0 < target d (1/4) :=
    (fixed_right (x := 1/4) (left_mem_Icc.mpr h)).eventually (lt_mem_nhds sign_left)
  have hr : ∀ᶠ d in 𝓝 (0:ℝ), target d 1 < 0 :=
    (fixed_right (x := 1) (right_mem_Icc.mpr h)).eventually (gt_mem_nhds sign_right)
  have both := ((uniform_band hP).and (hv.and (hl.and hr))).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))
  obtain ⟨d,⟨hp,hv',gl,gr⟩,hd⟩ := (both.and self_mem_nhdsWithin).exists
  have hc : ContinuousOn (target d) band := by
    intro x hx
    have e : ContinuousAt (target d) x :=
      (eval_cont (hv' x hx)).comp (f := fun y : ℝ => (d,y)) (by fun_prop)
    exact e.continuousWithinAt
  obtain ⟨x,hx,hg⟩ := intermediate_value_Icc' h hc (show (0:ℝ) ∈ Icc _ _ from ⟨gr.le,gl.le⟩)
  have hvx := hv' x hx
  exact ⟨d,x,hd,hx,hp x hx,hvx,solve d x hvx.2.2.2.le hvx.2.2.1.ne',hg⟩

end
end GHUX.Fold.Sec
