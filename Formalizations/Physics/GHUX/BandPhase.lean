/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.BandProfile
public import Mathlib.Analysis.Complex.Basic

/-!
# Internal phase, number of roots and optimality

The starting points are the scalar identity of the four minors and an analytic denominator
without zeros at positive transfer. For the box of the paper, the phase condition, the
independence of m and the multiset of multiplicities are proved. A rational witness realizes
three distinct positive roots. The earlier matrix identity of the four minors plays no role in
the polynomial classification.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Band
noncomputable section
open Set
open scoped ComplexConjugate

variable {t q r x δ T u a b m : ℝ} {α β : ℂ}

def reduced (t q r u T x : ℝ) :=
  RingZeros.U t q r x 1 ^ 2 - u*RingZeros.C t q r x 1 ^ 2 -
    T*x*(RingZeros.B t q r x 1 ^ 2 - u*t^2*RingZeros.W t q r x 1 ^ 2)

theorem normalized_level (hq : 0 < q) (t r δ T x : ℝ) :
    let v := normalized t q r δ
    let w := normalized t q r (-δ)
    (2*q)^2 * Z t v w T x = K v w * reduced t q r (δ^2) T x := by
  intro v w
  calc
    _ = K v w*((2*q*A v x)*(2*q*A w x)) - T*x*((2*q*D t v x)*(2*q*D t w x)) := by
      unfold Z F
      ring
    _ = _ := by
      dsimp only [v,w]
      rw [normalized_A hq, normalized_A hq, normalized_D hq, normalized_D hq]
      have hk : K (normalized t q r δ) (normalized t q r (-δ)) = (2+δ)*(2+ -δ) := rfl
      rw [hk]
      unfold reduced
      ring

theorem reduced_analytic (t q r u T x : ℝ) : AnalyticAt ℝ (reduced t q r u T) x := by
  unfold reduced RingZeros.U RingZeros.C RingZeros.L RingZeros.B RingZeros.P RingZeros.W
    RingZeros.K
  fun_prop

theorem real_band (hb : RingZeros.Box t q r) (hu : 0 < u) (hu' : u ≤ 1/100000000) :
    ∃ (lo : ℝ) (hi : Option ℝ), 0 < lo ∧ (∀ y, hi = some y → lo < y) ∧
      (hi ≠ none ↔ RingZeros.B t q r 0 1 + Real.sqrt u*t*RingZeros.W t q r 0 1 < 0) ∧
      ∀ T : ℝ, 0 < T → Shape (reduced t q r u T) (Ioi 0) (orders lo hi T) := by
  have hq : 0 < q := by linarith only [hb.qlo]
  let δ := Real.sqrt u
  have hd : 0 < δ := Real.sqrt_pos.mpr hu
  have he : δ^2 = u := Real.sq_sqrt hu.le
  have hd' : δ ≤ 1/10000 := by nlinarith only [he,hu']
  obtain ⟨g⟩ := ring_chart hb hd hd'
  obtain ⟨lo,hi,hlo,hhi,hh,h⟩ := thresholds g
  refine ⟨lo,hi,hlo,hhi,hh.trans (left_iff hb hd g),?_⟩
  intro T ht
  let k := K (normalized t q r δ) (normalized t q r (-δ))
  have hk : 0 < k := k_pos g
  refine shape_factor (u := fun _ => (2*q)^2/k) (h T ht) ?_
    (fun _ _ => analyticAt_const) (fun _ _ => by positivity) ?_
  · intro y _
    unfold Z F D A J
    fun_prop
  · intro y
    rw [smul_eq_mul,← mul_div_assoc]
    apply (eq_div_iff hk.ne').mpr
    have hh' := normalized_level hq t r δ T y
    dsimp only at hh'
    rw [he] at hh'
    exact (mul_comm _ _).trans (hh'.symm.trans (mul_comm _ _))

theorem numerator_real (ha : 0 < a) (t q r b x : ℝ) :
    RingZeros.N t q r b a x 1 = a * reduced t q r (a*b) (b/a) x := by
  unfold RingZeros.N reduced
  field_simp
  ring

def leftTerm (t q r b x : ℝ) :=
  RingZeros.U t q r x 1 ^ 2 + b^2*x*t^2*RingZeros.W t q r x 1 ^ 2

def rightTerm (t q r a x : ℝ) :=
  x*RingZeros.B t q r x 1 ^ 2 + a^2*RingZeros.C t q r x 1 ^ 2

def amplitude (m t q r : ℝ) (α β : ℂ) (Δ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (((m^2*t^4 : ℝ) : ℂ)/Δ x) *
    (conj α*(leftTerm t q r ‖β‖ x : ℂ)-β*(rightTerm t q r ‖α‖ x : ℂ))

def aligned (α β : ℂ) : Prop := ∃ y : ℝ, 0 < y ∧ α*β = (y : ℂ)

theorem positive_terms (hb : RingZeros.Box t q r) (hx : 0 < x) (ha : 0 < a) (hb' : 0 < b) :
    0 < leftTerm t q r b x ∧ 0 < rightTerm t q r a x := by
  have ht : 0 < t := by linarith only [hb.tlo]
  have hw := positive_W hb hx.le
  constructor
  · unfold leftTerm; positivity
  · by_cases hc : RingZeros.C t q r x 1 = 0
    · have hpos := shifted_gap hb (by norm_num : |(0:ℝ)| ≤ 1/10000) hx.le
      simp only [hc,zero_mul,add_zero] at hpos
      unfold rightTerm
      positivity
    · unfold rightTerm
      positivity

theorem phase_necessary (hb : RingZeros.Box t q r) (hm : 0 < m)
    (ha : 0 < ‖α‖) (hb' : 0 < ‖β‖) {Δ : ℝ → ℂ} (hx : 0 < x) (hd : Δ x ≠ 0)
    (hz : amplitude m t q r α β Δ x = 0) : aligned α β := by
  have ht : 0 < t := by linarith only [hb.tlo]
  have hu : (((m^2*t^4:ℝ):ℂ)/Δ x) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hd
  obtain ⟨hl,hr⟩ := positive_terms hb hx ha hb'
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu)
  refine ⟨‖α‖^2 * leftTerm t q r ‖β‖ x / rightTerm t q r ‖α‖ x,
    div_pos (by positivity) hr,?_⟩
  rw [Complex.ofReal_div,Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, eq_div_iff (Complex.ofReal_ne_zero.mpr hr.ne')]
  rw [mul_assoc, ← he, ← mul_assoc]

theorem alignment (ha : 0 < ‖α‖) (h : aligned α β) : β = conj α * ((‖β‖/‖α‖ : ℝ) : ℂ) := by
  obtain ⟨y,hy,he⟩ := h
  have hf : ‖α‖*‖β‖ = y := by rw [← norm_mul,he,Complex.norm_of_nonneg hy.le]
  apply mul_left_cancel₀ (norm_pos_iff.mp ha)
  rw [he,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,
    ← hf]
  congr 1
  field_simp

theorem aligned_amplitude (ha : 0 < ‖α‖) (h : aligned α β) (m t q r x : ℝ)
    (Δ : ℝ → ℂ) : amplitude m t q r α β Δ x =
      reduced t q r (‖α‖*‖β‖) (‖β‖/‖α‖) x • ((((m^2*t^4:ℝ):ℂ)/Δ x)*conj α) := by
  have hf : leftTerm t q r ‖β‖ x -
      (‖β‖/‖α‖) * rightTerm t q r ‖α‖ x = reduced t q r (‖α‖*‖β‖) (‖β‖/‖α‖) x := by
    unfold leftTerm rightTerm reduced
    field_simp
    ring
  unfold amplitude
  rw [Complex.real_smul,← hf,Complex.ofReal_sub,Complex.ofReal_mul (‖β‖/‖α‖)]
  linear_combination - (((m^2*t^4:ℝ):ℂ)/Δ x) * ((rightTerm t q r ‖α‖ x : ℂ)) * alignment ha h

theorem phase_iff (hb : RingZeros.Box t q r) (hm : 0 < m)
    (ha : 0 < ‖α‖) (ha' : ‖α‖ ≤ 1/5000) (hb' : 0 < ‖β‖) (hb'' : ‖β‖ ≤ 1/100000)
    {Δ : ℝ → ℂ} (hd : ∀ x, 0 < x → Δ x ≠ 0) :
    (∃ x : ℝ, 0 < x ∧ amplitude m t q r α β Δ x = 0) ↔ aligned α β := by
  constructor
  · rintro ⟨x,hx,hz⟩
    exact phase_necessary hb hm ha hb' hx (hd x hx) hz
  · intro h
    obtain ⟨x,hx,hz⟩ := RingZeros.exists_positive_zero hb hb' hb'' ha ha'
    rw [numerator_real ha] at hz
    refine ⟨x,hx,?_⟩
    rw [aligned_amplitude ha h,(mul_eq_zero.mp hz).resolve_left ha.ne',zero_smul]

theorem mass_independent (ht : 0 < t) (hm : 0 < m) {n : ℝ} (hn : 0 < n)
    {Δ Γ : ℝ → ℂ} (hd : Δ x ≠ 0) (hg : Γ x ≠ 0) (α β : ℂ) (q r : ℝ) :
    amplitude m t q r α β Δ x = 0 ↔ amplitude n t q r α β Γ x = 0 := by
  have hm' : (((m^2*t^4:ℝ):ℂ)/Δ x) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hd
  have hn' : (((n^2*t^4:ℝ):ℂ)/Γ x) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hg
  unfold amplitude
  rw [mul_eq_zero,mul_eq_zero (a := (((n^2*t^4:ℝ):ℂ)/Γ x)),or_iff_right hm',or_iff_right hn']

theorem physical_band (hb : RingZeros.Box t q r) (hm : 0 < m)
    (ha : 0 < ‖α‖) (ha' : ‖α‖ ≤ 1/5000) (hb' : 0 < ‖β‖) (hb'' : ‖β‖ ≤ 1/100000)
    (h : aligned α β) {Δ : ℝ → ℂ} (hd : ∀ x, 0 < x → Δ x ≠ 0)
    (han : ∀ x, 0 < x → AnalyticAt ℝ Δ x) :
    ∃ (lo : ℝ) (hi : Option ℝ), 0 < lo ∧ (∀ y, hi = some y → lo < y) ∧
      (hi ≠ none ↔ RingZeros.B t q r 0 1 +
        Real.sqrt (‖α‖*‖β‖)*t*RingZeros.W t q r 0 1 < 0) ∧
      Shape (amplitude m t q r α β Δ) (Ioi 0) (orders lo hi (‖β‖/‖α‖)) ∧
      ((orders lo hi (‖β‖/‖α‖)).sum = count lo hi (‖β‖/‖α‖) ∧
        (count lo hi (‖β‖/‖α‖) = 1 ∨ count lo hi (‖β‖/‖α‖) = 3)) := by
  have ht : 0 < t := by linarith only [hb.tlo]
  have hu : ‖α‖*‖β‖ ≤ 1/100000000 := by
    calc
      _ ≤ (1/5000:ℝ)*(1/100000) := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨lo,hi,hlo,hhi,hh,hsh⟩ := real_band hb (mul_pos ha hb') hu
  refine ⟨lo,hi,hlo,hhi,hh,?_,band_count _ _ _ hhi⟩
  refine shape_factor (u := fun x => ((((m^2*t^4:ℝ):ℂ)/Δ x)*conj α))
    (hsh _ (div_pos hb' ha)) (fun _ _ => reduced_analytic _ _ _ _ _ _) ?_ ?_
    (fun x => aligned_amplitude ha h m t q r x Δ)
  · intro x hx
    exact (analyticAt_const.div (han x hx) (hd x hx)).mul analyticAt_const
  · intro x hx
    exact mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (hd x hx))
      ((map_ne_zero (starRingEnd ℂ)).mpr (norm_pos_iff.mp ha))

/-- The upper bound is attained inside the box. Endpoints are rational. -/
theorem sharp :
    let f := RingZeros.N 1 (3/10) (2/5) (1/100000000) (1/10000)
    ∃ x ∈ Ioo (0:ℝ) (79/100), ∃ y ∈ Ioo (79/100:ℝ) 1, ∃ z ∈ Ioo (1:ℝ) 40000,
      f x 1 = 0 ∧ f y 1 = 0 ∧ f z 1 = 0 := by
  intro f
  let g := fun x => f x 1
  have hc : Continuous g := by
    unfold g f RingZeros.N RingZeros.U RingZeros.B RingZeros.C RingZeros.L RingZeros.P
      RingZeros.W RingZeros.K
    fun_prop
  have hp : 0 < g 0 ∧ g (79/100) < 0 ∧ 0 < g 1 ∧ g 40000 < 0 := by
    norm_num [g,f,RingZeros.N,RingZeros.U,RingZeros.B,RingZeros.C,RingZeros.L,
      RingZeros.P,RingZeros.W,RingZeros.K]
  obtain ⟨x,hx,hx'⟩ := zero_down (by norm_num : (0:ℝ) < 79/100) hc.continuousOn hp.1 hp.2.1
  obtain ⟨y,hy,hy'⟩ := zero_up (by norm_num : (79/100:ℝ) < 1) hc.continuousOn hp.2.1 hp.2.2.1
  obtain ⟨z,hz,hz'⟩ := zero_down (by norm_num : (1:ℝ) < 40000) hc.continuousOn hp.2.2.1 hp.2.2.2
  exact ⟨x,hx,y,hy,z,hz,hx',hy',hz'⟩

end
end GHUX.Band
