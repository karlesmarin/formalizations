/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeStability

/-!
# Stability of the probe with the odd readings

The two insertions are recovered without squaring them. The normalization costs only the inverse
square of the smaller portal.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Point

theorem ratioControl {c : Cost Point} (g : Geometry c) : Known c nextRatio := by
  let kc := Known.const c
  have rq := g.rr.div ((kc 2).mul g.qq) (by norm_num : (0 : ℝ)<1/5)
    (fun p => by linarith [p.hq.1])
  exact ((((g.mm.pow 2).add (g.qq.pow 2)).add ((kc 2).mul (g.tt.pow 2))).add (kc (193/16))).add rq

theorem oddObs11 (p : Point) :
    rawObserved true p 5 / p.mass = p.f^9*p.ell^2*signed11 p := by
  change realMoment p 11 / p.mass = _
  rw [realMoment,oddEleven,Complex.ofReal_re,← portalFactor p 9,div_eq_iff (massPos p).ne']
  unfold signed11
  ring

theorem oddObs13 (p : Point) :
    rawObserved true p 6 / p.mass = p.f^11*p.ell^2*signed13 nextRatio p := by
  change realMoment p 13 / p.mass = _
  rw [realMoment,oddThirteen,Complex.ofReal_re,← portalFactor p 11,div_eq_iff (massPos p).ne']
  ring

theorem knownOdd :
    Known (observedCost true) signed11 ∧ Known (observedCost true) (signed13 nextRatio) := by
  let k := Known.const (flat Point)
  have ka : Known (flat Point) a := flatKnown
    ⟨1/5000,by norm_num,fun p => by rw [abs_of_nonneg p.ha.1]; exact p.ha.2⟩
  have kb : Known (flat Point) b := flatKnown
    ⟨1/100000,by norm_num,fun p => by rw [abs_of_nonneg p.hb.1]; exact p.hb.2⟩
  have k13 : Known (flat Point) (signed13 nextRatio) :=
    (((k 4).mul ka).add (((k 2).mul kb).mul (ratioControl flatGeometry))).add (kb.pow 3)
  have d11 := ((denomControl flatGeometry 9).mul kb).replace fun p => (oddObs11 p).symm
  have d13 := ((denomControl flatGeometry 11).mul k13).replace fun p => (oddObs13 p).symm
  have g := measuredGeometry true
  refine ⟨((normalizedObserved true 5 d11.bound).div (denomControl g 9) (by norm_num)
    (denomFloor 9)).replace ?_, ((normalizedObserved true 6 d13.bound).div (denomControl g 11)
    (by norm_num) (denomFloor 11)).replace ?_⟩
  · intro p
    rw [oddObs11]
    apply mul_div_cancel_left₀
    linarith [denomFloor 9 p]
  · intro p
    rw [oddObs13]
    apply mul_div_cancel_left₀
    linarith [denomFloor 11 p]

theorem signedStability : ∃ K : ℝ, 0 ≤ K ∧ ∀ p z,
    diff f p z + diff m p z + diff q p z + diff r p z + diff t p z + diff a p z + diff b p z ≤
      K * (observedGap true p z / (portal p z)^2) := by
  let g := measuredGeometry true
  obtain ⟨a,b⟩ := signedReadout (ratioControl g) knownOdd.1 knownOdd.2
  exact (((((g.ff.change.add g.mm.change).add g.qq.change).add g.rr.change).add g.tt.change).add
    a.change).add b.change

end
end GHUX.Probe
