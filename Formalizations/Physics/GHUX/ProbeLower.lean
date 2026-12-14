/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeIdentify
public import Formalizations.Physics.GHUX.ProbeSignedCost

/-!
# Example forcing the inverse quadratic cost

In a fixed geometry only the first insertion is changed. The two lists of observables approach
each other like the square of the portal, while the distance between the insertions remains
fixed.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Point

def lowerPoint (m a : ℝ) (hm : 0 < m ∧ m ≤ 1/25) (ha : 0 ≤ a ∧ a ≤ 1/5000) : Point :=
  ⟨1000,1,3/10,2/5,m,a,0,by norm_num,by norm_num,by norm_num,by norm_num,hm,ha,by norm_num⟩

theorem lowerGeom (m a b : ℝ) (hm : 0 < m ∧ m ≤ 1/25)
    (ha : 0 ≤ a ∧ a ≤ 1/5000) (hb : 0 ≤ b ∧ b ≤ 1/5000) :
    SameGeometry (lowerPoint m a hm ha) (lowerPoint m b hm hb) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem lowEntryEq {p z : Point} (g : SameGeometry p z) (signed : Bool) :
    (∀ i : Fin 7, i.val < 5 → rawObserved signed p i = rawObserved signed z i) := by
  have crossEq : measuredCross p = measuredCross z := by
    simp only [measuredCross,probeRead,cross,H,g.ff,g.mm]
  have ma : realMoment p 2 = realMoment z 2 := by
    simp only [measureFirst,Point.mass,H,g.ff,g.mm]
  have m2 : realMoment p 4 = realMoment z 4 := by
    simp only [realMoment,fourthMoment,Complex.ofReal_re,Point.mass,Point.g,H,g.ff,g.mm,g.qq]
  have hg (i : ℕ) (u : Point → ℝ) (hi : ∀ x, realMoment x i / realMoment x 2 = u x)
      (e : u p = u z) : realMoment p i = realMoment z i := by
    have pos : realMoment z 2 ≠ 0 := by rw [measureFirst]; exact (massPos z).ne'
    have v := hi p
    rw [ma,e,← hi z] at v
    exact (div_left_inj' pos).mp v
  have m3 := hg 6 geom3 (fun p => (measureGeom p).2.1)
    (by simp only [geom3,Point.g, W0, angle, U, H, Point.mass,g.ff,g.mm,g.qq,g.rr,g.tt])
  have m4 := hg 8 geom4 (fun p => (measureGeom p).2.2)
    (by simp only [geom4,Point.g,W0,W1,angle,U,V,H,Point.mass,g.ff,g.mm,g.qq,g.rr,g.tt])
  intro i hi
  fin_cases i
  · exact crossEq
  · exact ma
  · exact m2
  · exact m3
  · exact m4
  all_goals norm_num at hi

theorem gapLast {p z : Point} (g : SameGeometry p z) (signed : Bool) :
    observedGap signed p z =
      |rawObserved signed p 5 - rawObserved signed z 5| +
      |rawObserved signed p 6 - rawObserved signed z 6| := by
  unfold observedGap
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have a0 := lowEntryEq g signed 0 (by decide)
  have a1 := lowEntryEq g signed 1 (by decide)
  have a2 := lowEntryEq g signed 2 (by decide)
  have a3 := lowEntryEq g signed 3 (by decide)
  have a4 := lowEntryEq g signed 4 (by decide)
  simp only [Fin.succ_zero_eq_one] at *
  change |rawObserved signed p 0-rawObserved signed z 0| +
    (|rawObserved signed p 1-rawObserved signed z 1|+
    (|rawObserved signed p 2-rawObserved signed z 2|+
    (|rawObserved signed p 3-rawObserved signed z 3|+
    (|rawObserved signed p 4-rawObserved signed z 4|+
    (|rawObserved signed p 5-rawObserved signed z 5|+
     |rawObserved signed p 6-rawObserved signed z 6|))))) = _
  simp [a0,a1,a2,a3,a4]

def basePoint (m : ℝ) (hm : 0 < m ∧ m ≤ 1/25) := lowerPoint m 0 hm (by norm_num)
def sourcePoint (m : ℝ) (hm : 0 < m ∧ m ≤ 1/25) := lowerPoint m (1/5000) hm (by norm_num)

theorem samePortal (m : ℝ) (hm : 0 < m ∧ m ≤ 1/25) :
    portal (sourcePoint m hm) (basePoint m hm) = m := min_self _

theorem lowerOutput (m : ℝ) (hm : 0 < m ∧ m ≤ 1/25) :
    1/25000000 ≤ outputGap (sourcePoint m hm) (basePoint m hm) := by
  norm_num [outputGap,diff,joint,X,Y,Z,s,basePoint,sourcePoint,lowerPoint]

theorem lowerSignedOutput (m : ℝ) (hm : 0 < m ∧ m ≤ 1/25) :
    diff a (sourcePoint m hm) (basePoint m hm) = 1/5000 := by
  norm_num [diff,basePoint,sourcePoint,lowerPoint]

theorem sameReference (m : ℝ) (hm : 0 < m ∧ m ≤ 1/25) :
    withoutInsertions (sourcePoint m hm) = basePoint m hm := rfl

theorem evenLowerExample :
    ∃ B : ℝ, 0 < B ∧ ∀ m (hm : 0 < m ∧ m ≤ 1/25),
      rawGap (sourcePoint m hm) (basePoint m hm) ≤ B*m^2 := by
  obtain ⟨K,hK,cap⟩ := flatCorrections.2.bound
  refine ⟨(1000:ℝ)^14+1000^16*K,by positivity,?_⟩
  intro m hm
  let p := sourcePoint m hm
  let z := basePoint m hm
  have g : SameGeometry p z := lowerGeom m _ _ hm (by norm_num) (by norm_num)
  change observedGap false p z ≤ _
  rw [gapLast g]
  change |realMoment p 14-realMoment z 14| + |realMoment p 16-realMoment z 16| ≤ _
  have eq : withoutInsertions p = z := sameReference m hm
  have a := congrArg Complex.re (evenFourteen p)
  have b := congrArg Complex.re (evenSixteen p)
  change realMoment p 14-realMoment (withoutInsertions p) 14 = _ at a
  change realMoment p 16-realMoment (withoutInsertions p) 16 = _ at b
  rw [eq, Complex.ofReal_re] at a b
  rw [a,b]
  have k7 : |p.F7| ≤ 1 := by norm_num [p,sourcePoint,lowerPoint,F7,A,X,Y,s]
  have bnd : pathScale p ^ 2 ≤ m^2 := by
    change (2*m*(3/10)*1^2)^2 ≤ m^2
    nlinarith [sq_nonneg m]
  have fact : p.f = 1000 := rfl
  have p7 := mul_le_mul bnd k7 (abs_nonneg _) (sq_nonneg m)
  have p8 := mul_le_mul bnd (cap p) (abs_nonneg _) (sq_nonneg m)
  simp only [fact,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000),
    abs_of_nonneg (sq_nonneg (pathScale p))] 
  have e7 := mul_le_mul_of_nonneg_left p7 (by norm_num : (0 : ℝ) ≤ 1000^14)
  have e8 := mul_le_mul_of_nonneg_left p8 (by norm_num : (0 : ℝ) ≤ 1000^16)
  linarith

theorem signedLowerExample :
    ∃ B : ℝ, 0 < B ∧ ∀ m (hm : 0 < m ∧ m ≤ 1/25),
      observedGap true (sourcePoint m hm) (basePoint m hm) ≤ B*m^2 := by
  refine ⟨(1000:ℝ)^13,by positivity,?_⟩
  intro m hm
  let p := sourcePoint m hm
  let z := basePoint m hm
  have g : SameGeometry p z := lowerGeom m _ _ hm (by norm_num) (by norm_num)
  rw [gapLast g]
  change |realMoment p 11-realMoment z 11| + |realMoment p 13-realMoment z 13| ≤ _
  simp only [realMoment,oddEleven,oddThirteen,Complex.ofReal_re]
  simp [p,z,sourcePoint,basePoint,lowerPoint,signed13,pathScale]
  rw [abs_of_nonneg (by nlinarith [sq_nonneg m])]
  nlinarith [sq_nonneg m]

end
end GHUX.Probe
