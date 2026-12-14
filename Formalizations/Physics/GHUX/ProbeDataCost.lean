/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeReference

/-!
# Uniform inversion bound from the physical data

The cost normalizes the distance of the seven observables by the smaller portal squared. The
conservative moments and the corrections are controlled separately and the seven stable
coordinates are recovered.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Point

def mCoord (p : Point) := p.f*p.m
def rawObserved (signed : Bool) (p : Point) : Fin 7 → ℝ :=
  ![measuredCross p,realMoment p 2,realMoment p 4,realMoment p 6,realMoment p 8,
    realMoment p (if signed then 11 else 14),realMoment p (if signed then 13 else 16)]
def observedGap (signed : Bool) (p z : Point) := ∑ i, |rawObserved signed p i - rawObserved signed z i|
abbrev rawEven := rawObserved false
abbrev rawGap := observedGap false
def portal (p z : Point) := min p.m z.m

theorem gapPos (signed : Bool) (p z : Point) : 0 ≤ observedGap signed p z :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem observedGapSym (signed : Bool) (p z : Point) : observedGap signed p z = observedGap signed z p := by
  apply Finset.sum_congr rfl
  intro i _
  exact abs_sub_comm _ _

theorem portalPos (p z : Point) : 0 < portal p z := lt_min p.hm.1 z.hm.1

def observedCost (signed : Bool) : Cost Point :=
  ⟨fun p z => observedGap signed p z / (portal p z)^2,
    fun p z => div_nonneg (gapPos signed p z) (sq_nonneg _),
    fun p z => by rw [observedGapSym]; simp only [portal, min_comm]⟩

theorem rawEntry (signed : Bool) (i : Fin 7) (p z : Point) : |rawObserved signed p i - rawObserved signed z i| ≤ observedGap signed p z := by
  apply Finset.single_le_sum (f := fun i => |rawObserved signed p i - rawObserved signed z i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

theorem portal_le_left (p z : Point) : portal p z ≤ p.m := min_le_left _ _
theorem portalSmall (p z : Point) : portal p z ≤ 1 :=
  (portal_le_left p z).trans (p.hm.2.trans (by norm_num))

theorem rawChange (signed : Bool) (i : Fin 7) : Varies (observedCost signed) (diff fun p => rawObserved signed p i) := by
  refine ⟨1,zero_le_one,fun p z => ?_⟩
  change |rawObserved signed p i - rawObserved signed z i| ≤ 1 * (observedGap signed p z / (portal p z)^2)
  rw [one_mul]
  have h : (portal p z)^2 ≤ 1 := by
    simpa using (sq_le_sq₀ (portalPos p z).le zero_le_one).mpr (portalSmall p z)
  exact (rawEntry signed i p z).trans (le_div_self (gapPos signed p z) (sq_pos_of_pos (portalPos p z)) h)

theorem flatGeometry : Geometry (flat Point) :=
  ⟨flatKnown smallF,flatKnown smallT,flatKnown smallQ,flatKnown smallR,flatKnown smallM⟩

theorem normalizedObserved (signed : Bool) (i : Fin 7) (hout : Small fun p => rawObserved signed p i / p.mass) :
    Known (observedCost signed) (fun p => rawObserved signed p i / p.mass) := by
  obtain ⟨K,hK,hs⟩ := hout
  refine ⟨⟨K,hK,hs⟩,⟨(1+K)/500^2,by positivity,?_⟩⟩
  intro p z
  have hn := normalizeRead (u := rawObserved signed p i) (v := rawObserved signed z i)
    (portalPos p z) (portal_le_left p z) (hs z)
  have he : |p.mass-z.mass| ≤ observedGap signed p z := by
    simpa [rawObserved,measureFirst] using rawEntry signed 1 p z
  have up : |rawObserved signed p i-rawObserved signed z i| + K*|p.mass-z.mass| ≤ (1+K)*observedGap signed p z := by
    rw [add_mul,one_mul]
    exact add_le_add (rawEntry signed i p z) (mul_le_mul_of_nonneg_left he hK)
  have hu : 0 < (500:ℝ)^2*portal p z^2 := by have := portalPos p z; positivity
  have w := hn.trans (div_le_div_of_nonneg_right up hu.le)
  unfold diff
  refine w.trans_eq ?_
  change (1+K)*observedGap signed p z / (500^2*portal p z^2) = (1+K)/500^2*(observedGap signed p z/portal p z^2)
  ring

abbrev evenCost := observedCost false

theorem boundedNormalize (i : Fin 7) (out : Small fun p => rawEven p i / p.mass) :
    Known evenCost (fun p => rawEven p i / p.mass) := normalizedObserved false i out

end
end GHUX.Probe
