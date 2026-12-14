/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeDataCost

/-!
# Control of the five geometric readings

The bound of the scale, the Dirac mass and the normalized moments is proved. The minimal
denominator appears squared only once.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Point

theorem rawMass (signed : Bool) : Known (observedCost signed) mass := by
  have b : Known (flat Point) mass := (flatGeometry.ff.pow 2).mul (flatGeometry.mm.pow 2)
  exact ⟨b.bound,(rawChange signed 1).mono (by intro p z; simp [rawObserved, measureFirst])⟩

theorem rawCross (signed : Bool) : Known (observedCost signed) measuredCross := by
  have b : Known (flat Point) cross :=
    ((flatGeometry.ff.pow 2).mul flatGeometry.mm).mul (Known.const _ (1/4))
    |>.replace (fun p => by simp only [cross,H]; ring)
  refine ⟨(b.replace (b := measuredCross) (fun p => (probeRead p).symm)).bound,
    (rawChange signed 0).mono ?_⟩
  intro p z
  exact le_rfl

theorem scaleControl (signed : Bool) : Known (observedCost signed) scaleRead := by
  have b : Known (flat Point) scaleRead := (flatGeometry.ff.pow 2).replace
    (fun p => (scaleRead_eq p).symm)
  obtain ⟨C,hC,hb⟩ := (rawCross signed).bound
  obtain ⟨K,hK,hk⟩ := b.bound
  refine ⟨⟨K,hK,hk⟩,⟨(32*C+K)/500^2,by positivity,?_⟩⟩
  intro p z
  have u := normalizeRead (u := 16*measuredCross p^2) (v := 16*measuredCross z^2)
    (portalPos p z) (portal_le_left p z) (by simpa [measuredCross,probeRead,scaleRead] using hk z)
  have f : |16*measuredCross p^2-16*measuredCross z^2| ≤ 32*C*observedGap signed p z := by
    have e : |measuredCross p+measuredCross z| ≤ 2*C := by
      linarith [(abs_add_le ..).trans (add_le_add (hb p) (hb z))]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<16), sq_sub_sq, abs_mul]
    have w := mul_le_mul (rawEntry signed 0 p z) e (abs_nonneg _) (gapPos signed p z)
    change |measuredCross p-measuredCross z| * |measuredCross p+measuredCross z| ≤ _ at w
    linarith
  have wm : |p.mass-z.mass| ≤ observedGap signed p z := by
    simpa [rawObserved,measureFirst] using rawEntry signed 1 p z
  have up : |16*measuredCross p^2-16*measuredCross z^2| + K*|p.mass-z.mass| ≤
      (32*C+K)*observedGap signed p z := by
    rw [add_mul]
    exact add_le_add f (mul_le_mul_of_nonneg_left wm hK)
  have h : 0 < (500:ℝ)^2*portal p z^2 := by have := portalPos p z; positivity
  have w := u.trans (div_le_div_of_nonneg_right up h.le)
  unfold diff
  simp only [measuredCross,probeRead] at w
  refine w.trans_eq ?_
  change (32*C+K)*observedGap signed p z/(500^2*portal p z^2) =
    (32*C+K)/500^2*(observedGap signed p z/portal p z^2)
  ring

theorem massRootControl (signed : Bool) : Known (observedCost signed) mCoord := by
  have h := flatGeometry.ff.mul flatGeometry.mm
  refine ⟨h.bound,⟨1,zero_le_one,?_⟩⟩
  intro p z
  have sc : 0 < portal p z := portalPos p z
  have sm : portal p z ≤ 1 := portalSmall p z
  have maj : portal p z^2 ≤ mCoord p+mCoord z := by
    have h1 := mul_le_mul_of_nonneg_right (p.hf.1 : 500 ≤ p.f) p.hm.1.le
    have h2 := mul_le_mul_of_nonneg_left sm sc.le
    have hp : 0 ≤ mCoord z := mul_nonneg z.fp.le z.hm.1.le
    unfold mCoord at hp ⊢
    rw [mul_one] at h2
    nlinarith [portal_le_left p z]
  unfold diff
  change |mCoord p-mCoord z| ≤ 1 * (observedGap signed p z / portal p z^2)
  rw [one_mul, le_div_iff₀ (sq_pos_of_pos sc)]
  have he : |mCoord p^2-mCoord z^2| ≤ observedGap signed p z := by
    have hp (p : Point) : mCoord p^2 = p.mass := by unfold mCoord Point.mass H; ring
    rw [hp,hp]
    simpa [rawObserved,measureFirst] using rawEntry signed 1 p z
  rw [sq_sub_sq,abs_mul,mul_comm] at he
  exact (mul_le_mul_of_nonneg_left (maj.trans (le_abs_self _)) (abs_nonneg _)).trans he

theorem measuredGeometry (signed : Bool) : Geometry (observedCost signed) := by
  let kc := Known.const (flat Point)
  have flatG : Known (flat Point) g :=
    (((flatGeometry.ff.pow 2).mul (flatGeometry.mm.pow 2)).add
      ((flatGeometry.ff.pow 2).mul ((kc (1/16)).add (flatGeometry.qq.pow 2))))
  have flatU : Known (flat Point) U :=
    ((flatKnown smallAngle).pow 2).add (flatGeometry.tt.pow 2)
  have flatV : Known (flat Point) V :=
    ((((kc 4).add (flatGeometry.tt.pow 2)).mul flatU).add
      ((flatGeometry.rr.pow 2).mul ((flatKnown smallAngle).pow 2))).add
      (((kc 4).mul (flatGeometry.tt.pow 2)).mul (flatKnown smallAngle))
  have flatW0 : Known (flat Point) W0 :=
    ((((flatGeometry.ff.pow 2).pow 2).mul (flatGeometry.qq.pow 2)).mul flatU)
  have flatW1 : Known (flat Point) W1 :=
    ((((flatGeometry.ff.pow 2).pow 3).mul (flatGeometry.qq.pow 2)).mul flatV)
  have flat3 : Known (flat Point) geom3 := (flatG.pow 2).add flatW0
  have flat4 : Known (flat Point) geom4 :=
    (((flatG.pow 3).add (((kc 2).mul flatG).mul flatW0)).add flatW1)
  have hg (p : Point) : rawObserved signed p 2 / p.mass = p.g := by
    simpa [rawObserved,measureFirst] using (measureGeom p).1
  have h3 (p : Point) : rawObserved signed p 3 / p.mass = p.geom3 := by
    simpa [rawObserved,measureFirst] using (measureGeom p).2.1
  have h4 (p : Point) : rawObserved signed p 4 / p.mass = p.geom4 := by
    simpa [rawObserved,measureFirst] using (measureGeom p).2.2
  exact geometryRead (rawMass signed) (scaleControl signed) (massRootControl signed)
    ((normalizedObserved signed 2 (flatG.replace (fun p => (hg p).symm)).bound).replace hg)
    ((normalizedObserved signed 3 (flat3.replace (fun p => (h3 p).symm)).bound).replace h3)
    ((normalizedObserved signed 4 (flat4.replace (fun p => (h4 p).symm)).bound).replace h4)

end
end GHUX.Probe
