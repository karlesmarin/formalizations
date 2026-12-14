/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeGeometry
public import Formalizations.Physics.GHUX.ProbeSecant

/-!
# Inversion with normalized data of the probe

The geometric coordinates and the three quadratic components of the insertions are controlled by
the normalized observables.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Point

theorem smallF : Small f :=
  ⟨5000,by norm_num,fun p => by rw [abs_of_pos p.fp]; exact p.hf.2⟩
theorem smallT : Small t :=
  ⟨6/5,by norm_num,fun p => by rw [abs_of_pos p.tp]; exact p.ht.2⟩
theorem smallQ : Small q :=
  ⟨2/5,by norm_num,fun p => by rw [abs_of_pos p.qp]; exact p.hq.2⟩
theorem smallR : Small r :=
  ⟨1/2,by norm_num,fun p => by rw [abs_of_pos p.rp]; exact p.hr.2⟩
theorem smallM : Small m :=
  ⟨1/25,by norm_num,fun p => by rw [abs_of_pos p.hm.1]; exact p.hm.2⟩
theorem smallAngle : Small angle :=
  ⟨13/4,by norm_num,fun p => by
    rw [abs_of_pos (show 0 < p.angle by linarith [p.angleBox.1])]
    exact p.angleBox.2⟩

structure Geometry (c : Cost Point) : Prop where
  ff : Known c f
  tt : Known c t
  qq : Known c q
  rr : Known c r
  mm : Known c m

theorem finishGeometry {c : Cost Point} (hf : Known c f) (hm : Known c m)
    (hq : Known c q) (hu : Known c U) (hv : Known c V) : Geometry c := by
  have ht : Known c aux := (hu.mul ((Known.const c 8).add hu)).sub hv
  have hh : Known c angle := by
    refine ⟨smallAngle,((ht.change.add (hu.change.scale 2 (by norm_num))).add
      (hq.change.scale 68 (by norm_num))).mono fun p z => z.angleControl p⟩
  have hr : Known c r := (((Known.const c 4).mul hq).mul
    (hh.sub (Known.const c 2))).replace rAngle
  have hs : Known c (fun p => p.t^2) := (hu.sub (hh.pow 2)).replace
    (fun p => by rw [U]; ring)
  exact ⟨hf,hs.root (by norm_num : (0 : ℝ) < 2/5) (fun p => p.ht.1) smallT,hq,hr,hm⟩

theorem insertionControl {c : Cost Point} (h₁ : Known c F7) (h₂ : Known c res)
    (h₃ : Known c A) (h₄ : Known c core) (h₅ : Known c B) : Varies c joint := by
  have g : Varies c gap :=
    ((((h₁.change.add h₃.change).add h₂.change).add h₄.change).add h₅.change)
  exact (g.scale 6 (by norm_num)).mono both

end
end GHUX.Probe
