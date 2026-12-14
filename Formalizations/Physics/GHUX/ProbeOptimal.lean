/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeLower
public import Formalizations.Physics.GHUX.SoloOuter

/-!
# Norms of the exterior product and optimal order of the inversion

Compares the three quadratic coordinates and the usual Frobenius norm. An explicit family proves
that no uniform bound can improve on the inverse square of the same minimal portal.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Point

def outerGap (p z : Point) := Real.sqrt (GHUX.Solo.frobSq p.a p.b z.a z.b)

theorem frobUpper (p z : Point) : outerGap p z ≤ 4 * joint p z := by
  obtain ⟨pa,pb,pc⟩ := coordinates p
  obtain ⟨za,zb,zc⟩ := coordinates z
  have ha : |p.a^2-z.a^2| ≤ diff X p z + diff Y p z + 2*diff Z p z := by
    rw [pa,za]
    unfold diff
    have e : p.Y+p.X-2*p.Z-(z.Y+z.X-2*z.Z) =
        (p.X-z.X)+(p.Y-z.Y)-2*(p.Z-z.Z) := by ring
    rw [e]
    have h := abs_sub ((p.X-z.X)+(p.Y-z.Y)) (2*(p.Z-z.Z))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith [abs_add_le (p.X-z.X) (p.Y-z.Y)]
  have hb : |p.a*p.b-z.a*z.b| ≤ diff Z p z+diff X p z := by
    rw [pb,zb]
    unfold diff
    rw [show p.Z-p.X-(z.Z-z.X)=(p.Z-z.Z)-(p.X-z.X) by ring]
    exact abs_sub .. 
  have hc : |p.b^2-z.b^2| = diff X p z := by rw [pc,zc]; rfl
  have absBound : outerGap p z ≤ |p.a^2-z.a^2|+2*|p.a*p.b-z.a*z.b|+|p.b^2-z.b^2| := by
    unfold outerGap GHUX.Solo.frobSq
    have i := abs_nonneg (p.a^2-z.a^2)
    have j := abs_nonneg (p.a*p.b-z.a*z.b)
    have k := abs_nonneg (p.b^2-z.b^2)
    apply Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
    nlinarith [sq_abs (p.a^2-z.a^2),sq_abs (p.a*p.b-z.a*z.b),sq_abs (p.b^2-z.b^2),
      mul_nonneg i j,mul_nonneg i k,mul_nonneg j k,sq_nonneg |p.a*p.b-z.a*z.b|]
  have hy : 0 ≤ diff Y p z := abs_nonneg _
  unfold joint
  linarith

def geomGap (p z : Point) := diff f p z + diff m p z + diff q p z + diff r p z + diff t p z

theorem frobeniusStability : ∃ K : ℝ, 0 ≤ K ∧ ∀ p z,
    geomGap p z + outerGap p z ≤ K * (rawGap p z / (portal p z)^2) := by
  obtain ⟨K,hK,h⟩ := evenStability
  refine ⟨4*K,by positivity,fun p z => ?_⟩
  have g : 0 ≤ geomGap p z := by unfold geomGap diff; positivity
  have w := mul_le_mul_of_nonneg_left (h p z) (by norm_num : (0:ℝ) ≤ 4)
  have e : outputGap p z = geomGap p z + joint p z := rfl
  rw [e] at w
  linarith [frobUpper p z]

theorem lowerFrob (m : ℝ) (hm : 0 < m ∧ m ≤ 1/25) :
    outerGap (sourcePoint m hm) (basePoint m hm) = 1/25000000 := by
  have e : GHUX.Solo.frobSq (sourcePoint m hm).a (sourcePoint m hm).b
      (basePoint m hm).a (basePoint m hm).b = (1/25000000 : ℝ)^2 := by
    norm_num [GHUX.Solo.frobSq,sourcePoint,basePoint,lowerPoint]
  rw [outerGap,e,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/25000000)]

theorem optimalEven :
    ∃ c : ℝ, 0 < c ∧ ∀ m (_hm : 0 < m ∧ m ≤ 1/25) K,
      (∀ p z : Point, m ≤ p.m → m ≤ z.m →
        geomGap p z + outerGap p z ≤ K*rawGap p z) → c ≤ K*m^2 := by
  obtain ⟨B,hB,h⟩ := evenLowerExample
  refine ⟨(1/25000000)/B,by positivity,fun m hm K inv => ?_⟩
  let p := sourcePoint m hm
  let z := basePoint m hm
  have e := inv p z le_rfl le_rfl
  have pos : 0 ≤ geomGap p z := by unfold geomGap diff; positivity
  have ep : outerGap p z = 1/25000000 := lowerFrob m hm
  have a : 0 < K*rawGap p z := by linarith
  have k := pos_of_mul_pos_left a (gapPos false p z)
  have t := mul_le_mul_of_nonneg_left (h m hm) k.le
  apply (div_le_iff₀ hB).mpr
  linarith

theorem optimalSigned :
    ∃ c : ℝ, 0 < c ∧ ∀ m (_hm : 0 < m ∧ m ≤ 1/25) K,
      (∀ p z : Point, m ≤ p.m → m ≤ z.m →
        geomGap p z + diff a p z + diff b p z ≤ K*observedGap true p z) → c ≤ K*m^2 := by
  obtain ⟨B,hB,h⟩ := signedLowerExample
  refine ⟨(1/5000)/B,by positivity,fun m hm K inv => ?_⟩
  let p := sourcePoint m hm
  let z := basePoint m hm
  have e := inv p z le_rfl le_rfl
  have pos : 0 ≤ geomGap p z := by unfold geomGap diff; positivity
  have ep : diff a p z = 1/5000 := lowerSignedOutput m hm
  have h2 : 0 ≤ diff b p z := abs_nonneg _
  have a : 0 < K*observedGap true p z := by linarith
  have k := pos_of_mul_pos_left a (gapPos true p z)
  have t := mul_le_mul_of_nonneg_left (h m hm) k.le
  apply (div_le_iff₀ hB).mpr
  linarith

end
end GHUX.Probe
