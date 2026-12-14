/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Chords
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bi-Lipschitz criterion via the closed cone of directions

For any continuous real linear observation on the T23 torus it is proved that the loss of
stability is equivalent to a chord or a tangent of the kernel. Sufficiency is obtained by
compactness on the sphere and necessity by explicit curves of phases. The product norm on the
space of three coordinates is used.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.ThreeTests
noncomputable section
open scoped ComplexConjugate
open GHUX.Secant

open Filter Set Topology
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {L : X →L[ℝ] Y} {x y h : X}

def BiLip (L : X →L[ℝ] Y) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x y, Torus x → Torus y →
    a*‖x-y‖ ≤ ‖L x-L y‖ ∧ ‖L x-L y‖ ≤ b*‖x-y‖

def admissible (h : X) : Prop := cubic h = 0 ∧ 0 ≤ heron h

theorem admissible_chord (hx : Torus x) (hy : Torus y) (hn : x ≠ y) :
    admissible (x-y) := by
  have hh : Chord (x-y) s(x,y) := chord_of_line (t := 1) hx hy hn (by rw [one_smul])
  rcases (chord_test (sub_ne_zero.mpr hn)).mp ⟨_,hh⟩ with ⟨hp,hh⟩|⟨hp,hh,_⟩
  · exact ⟨hp,hh.le⟩
  · exact ⟨hp,hh.ge⟩

theorem cubic_scale (t : ℝ) (h : X) : cubic (t • h) = t^3*cubic h := by
  have he : (t • h) 0*(t • h) 1*conj ((t • h) 2) =
      (↑(t^3):ℂ)*(h 0*h 1*conj (h 2)) := by
    simp only [Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
    ring
  rw [cubic,cubic,P,P,he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem heron_scale (t : ℝ) (h : X) : heron (t • h) = ‖t‖^4*heron h := by
  simp only [heron,H,Pi.smul_apply,norm_smul]
  ring

theorem admissible_scale (hh : admissible h) (t : ℝ) : admissible (t • h) :=
  ⟨by rw [cubic_scale,hh.1,mul_zero],by rw [heron_scale]; exact mul_nonneg (by positivity) hh.2⟩

private theorem unit_lower
    (hk : ∀ h : X, h ≠ 0 → admissible h → L h ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ h, ‖h‖ = 1 → admissible h → a ≤ ‖L h‖ := by
  let S := Metric.sphere (0:X) 1 ∩ {z | admissible z}
  have hc : IsClosed {z | admissible z} :=
    (isClosed_eq (show Continuous cubic by unfold cubic P; fun_prop) continuous_const).inter
      (isClosed_le continuous_const (show Continuous heron by unfold heron H; fun_prop))
  have hs : IsCompact S := (isCompact_sphere _ _).inter_right hc
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn hn L.continuous.norm.continuousOn
    have hz : x ≠ 0 := by
      have hh : ‖x‖ = 1 := by simpa using hx.1
      exact norm_ne_zero_iff.mp (by rw [hh]; exact one_ne_zero)
    refine ⟨‖L x‖,norm_pos_iff.mpr (hk x hz hx.2),fun h h1 hh => ?_⟩
    exact hm (show h ∈ S from ⟨by simpa using h1,hh⟩)
  · exact ⟨1,one_pos,fun h h1 hh => (hn ⟨h,by simpa using h1,hh⟩).elim⟩

theorem stable_of_cone
    (hk : ∀ h : X, h ≠ 0 → admissible h → L h ≠ 0) : BiLip L := by
  obtain ⟨a,ha,hl⟩ := unit_lower hk
  refine ⟨a,‖L‖+1,ha,by positivity,?_⟩
  intro x y hx hy
  rw [← map_sub]
  constructor
  · by_cases he : x = y
    · simp [he]
    have hn := sub_ne_zero.mpr he
    have hp := norm_pos_iff.mpr hn
    have hf : ‖‖x-y‖⁻¹ • (x-y)‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    have hh := hl _ hf (admissible_scale (admissible_chord hx hy he) _)
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      ← div_eq_inv_mul,le_div_iff₀ hp] at hh
    exact hh
  · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right one_pos.le) (norm_nonneg _))

def turn (u : ℂ) (r t : ℝ) := Complex.exp (Complex.I*r*t) * u

private theorem unit_turn {u : ℂ} (hu : Complex.normSq u = 1) (r t : ℝ) :
    Complex.normSq (turn u r t) = 1 := by
  rw [turn,Complex.normSq_mul,hu,mul_one,Complex.normSq_eq_norm_sq,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

private theorem turn_der (u : ℂ) (r : ℝ) :
    HasDerivAt (turn u r) (Complex.I*r*u) 0 := by
  have hh := (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (Complex.I*r)).cexp).mul_const u
  unfold turn
  simpa only [Complex.ofReal_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    one_mul,mul_one] using! hh

theorem path (hh : Tangent (h 0) (h 1) (h 2)) :
    ∃ p : ℝ → X, (∀ t, Torus (p t)) ∧ HasDerivAt p h 0 := by
  obtain ⟨u,v,r,s,hu,hv,ha,hb,hc⟩ := hh
  let p : ℝ → X := fun t => ![turn u r t,turn v s t,turn u r t*turn v s t]
  refine ⟨p,fun t => ⟨unit_turn hu _ _,unit_turn hv _ _,rfl⟩,hasDerivAt_pi.mpr ?_⟩
  intro i
  fin_cases i
  · change HasDerivAt (turn u r) (h 0) 0
    rw [ha]; exact turn_der _ _
  · change HasDerivAt (turn v s) (h 1) 0
    rw [hb]; exact turn_der _ _
  · change HasDerivAt (fun t => turn u r t*turn v s t) (h 2) 0
    rw [hc]
    convert (turn_der u r).mul (turn_der v s) using 1
    simp [turn]
    ring

theorem cone_of_stable (hb : BiLip L) (hn : h ≠ 0) (hh : admissible h) : L h ≠ 0 := by
  obtain ⟨a,b,ha,_,hl⟩ := hb
  have hd (x y : X) (hx : Torus x) (hy : Torus y) (t : ℝ) :
      a*‖t • (x-y)‖ ≤ ‖L (t • (x-y))‖ := by
    rw [map_smul,norm_smul,norm_smul,map_sub,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hl _ _ hx hy).1 (norm_nonneg _)
  intro hz
  have hp : a*‖h‖ ≤ ‖L h‖ := by
    rcases hh.2.eq_or_lt with he|he
    · obtain ⟨p,ht,hdp⟩ := path ((tangent_iff (coords hn)).mpr ⟨hh.1,he.symm⟩)
      have hs := hdp.tendsto_slope_zero
      exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hs.norm)
        (((L.continuous.tendsto _).comp hs).norm)
        (Eventually.of_forall fun _ => hd _ _ (ht _) (ht _) _)
    · obtain ⟨_,x,y,t,hx,hy,ht,hxy,_⟩ := (chord_test hn).mpr (Or.inl ⟨hh.1,he⟩)
      have hi := hd x y hx hy (2*t)⁻¹
      rwa [hxy,inv_smul_smul₀ (show (2*t:ℝ) ≠ 0 by positivity)] at hi
  rw [hz,norm_zero] at hp
  exact (mul_pos ha (norm_pos_iff.mpr hn)).not_ge hp

theorem bilip_iff : BiLip L ↔ ∀ h : X, h ≠ 0 → admissible h → L h ≠ 0 :=
  ⟨fun hb _ => cone_of_stable hb,stable_of_cone⟩

end
end GHUX.ThreeTests
