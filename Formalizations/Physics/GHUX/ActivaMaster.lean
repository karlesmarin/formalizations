/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ActivaAssembly

/-!
# `th:activa` (T10): consequences of `MasterBound`

From the uniform premise `MasterBound` (control of `(γ,X,Y,Z)` by `𝒟` with constant
`c·m_min⁻²`) one obtains clauses 1 and 2 in full and the upper halves of 4, 5 and 6.
No pending proofs and no axioms of its own.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Activa
open GHUX.Spectral GHUX.Spectral.Parameters

noncomputable section

theorem soloConst_of_master {c mmin : ℝ}
    (H : ∀ p p' : Parameters, InSub mmin p → InSub mmin p' →
      gdist p p' + xyzDist p p' ≤ c * mmin⁻¹ ^ 2 * ddist p p') :
    SoloConst mmin (3 * c * mmin⁻¹ ^ 2) := by
  intro p p' hp hp'
  have h1 := H p p' hp hp'
  have h2 := frobDist_le p p'
  have h3 := gdist_nonneg p p'
  have h4 := xyzDist_nonneg p p'
  nlinarith

/-- Clause 2 (and the upper half of clause 4) from `MasterBound`. -/
theorem lipschitz_of_master (h : MasterBound) : ActivaLipschitz := by
  obtain ⟨c, hc, H⟩ := h
  intro mmin hm
  by_cases hle : mmin ≤ 1/25
  · exact ⟨_, soloConst_of_master (H mmin hm hle)⟩
  · refine ⟨0, ?_⟩
    intro p p' hp
    exfalso
    have := hp.1.m.2
    have := hp.2
    linarith [not_le.mp hle]

/-- Clause 1 from `MasterBound`: the eight moments determine the seven parameters. -/
theorem injective_of_master (h : MasterBound) : ActivaInjective := by
  intro p p' hp hp' heq
  obtain ⟨c, hc, H⟩ := h
  have hm := hp.2
  have hm' := hp'.2
  set mm := min p.m p'.m with hmm
  have hmmpos : 0 < mm := lt_min hm hm'
  have hmmle : mm ≤ 1/25 := (min_le_left _ _).trans hp.1.m.2
  have s1 : InSub mm p := ⟨hp.1, min_le_left _ _⟩
  have s2 : InSub mm p' := ⟨hp'.1, min_le_right _ _⟩
  have hd : ddist p p' = 0 := by
    unfold ddist; simp [heq]
  have hb := H mm hmmpos hmmle p p' s1 s2
  rw [hd, mul_zero] at hb
  have g0 := gdist_nonneg p p'
  have x0 := xyzDist_nonneg p p'
  have g : gdist p p' = 0 := by linarith
  have x : xyzDist p p' = 0 := by linarith
  have fr : frobDist p p' = 0 :=
    le_antisymm (by have := frobDist_le p p'; linarith) (frobDist_nonneg p p')
  have hh : hdist p p' ^ 2 ≤ 0 := by
    have := hdist_sq_le_frob hp.1.a.1 hp.1.b.1 hp'.1.a.1 hp'.1.b.1
    rw [fr] at this; linarith
  have hh0 : hdist p p' = 0 := by nlinarith [hdist_nonneg p p']
  unfold gdist at g
  unfold hdist at hh0
  have a1 := abs_nonneg (p.f - p'.f)
  have a2 := abs_nonneg (p.t - p'.t)
  have a3 := abs_nonneg (p.q - p'.q)
  have a4 := abs_nonneg (p.r - p'.r)
  have a5 := abs_nonneg (p.m - p'.m)
  have a6 := abs_nonneg (p.a - p'.a)
  have a7 := abs_nonneg (p.b - p'.b)
  have z1 : |p.f - p'.f| = 0 := by linarith
  have z2 : |p.t - p'.t| = 0 := by linarith
  have z3 : |p.q - p'.q| = 0 := by linarith
  have z4 : |p.r - p'.r| = 0 := by linarith
  have z5 : |p.m - p'.m| = 0 := by linarith
  have z6 : |p.a - p'.a| = 0 := by linarith
  have z7 : |p.b - p'.b| = 0 := by linarith
  rw [abs_eq_zero, sub_eq_zero] at z1 z2 z3 z4 z5 z6 z7
  exact Parameters.ext z1 z2 z3 z4 z5 z6 z7

/-- Clause 4, upper half, from `MasterBound`. -/
theorem costOrder_upper_of_master (h : MasterBound) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ mmin : ℝ, 0 < mmin → mmin ≤ 1/25 →
      ∃ C : ℝ, SoloConst mmin C ∧ C ≤ c₂ * mmin⁻¹ ^ 2 := by
  obtain ⟨c, hc, H⟩ := h
  exact ⟨3 * c, by positivity, fun mmin hm hle =>
    ⟨_, soloConst_of_master (H mmin hm hle), le_refl _⟩⟩

/-- Clause 5, upper half (exponent `1/2` attained), from `MasterBound`. -/
theorem holder_upper_of_master (h : MasterBound) :
    ∀ mmin : ℝ, 0 < mmin → mmin ≤ 1/25 →
      ∃ C : ℝ, ∀ p p' : Parameters, InSub mmin p → InSub mmin p' →
        hdist p p' ≤ C * ddist p p' ^ ((1:ℝ)/2) := by
  obtain ⟨c, hc, H⟩ := h
  intro mmin hm hle
  refine ⟨3 * Real.sqrt (c * mmin⁻¹ ^ 2), ?_⟩
  intro p p' hp hp'
  have hb := H mmin hm hle p p' hp hp'
  have g0 := gdist_nonneg p p'
  have x0 := xyzDist_nonneg p p'
  have d0 := ddist_nonneg p p'
  have h1 := hdist_sq_le_frob hp.1.a.1 hp.1.b.1 hp'.1.a.1 hp'.1.b.1
  have h2 := frobDist_le p p'
  have h3 : hdist p p' ^ 2 ≤ 9 * (c * mmin⁻¹ ^ 2 * ddist p p') := by nlinarith
  have hK : 0 ≤ c * mmin⁻¹ ^ 2 := by positivity
  have e : ddist p p' ^ ((1:ℝ)/2) = Real.sqrt (ddist p p') := (Real.sqrt_eq_rpow _).symm
  rw [e]
  have : hdist p p' ≤ Real.sqrt (9 * (c * mmin⁻¹ ^ 2 * ddist p p')) :=
    Real.le_sqrt_of_sq_le h3
  calc hdist p p' ≤ Real.sqrt (9 * (c * mmin⁻¹ ^ 2 * ddist p p')) := this
    _ = 3 * Real.sqrt (c * mmin⁻¹ ^ 2) * Real.sqrt (ddist p p') := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hK]
      have : Real.sqrt 9 = 3 := by
        rw [show (9:ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [this]; ring

/-- Clause 6, upper half, from `MasterBound`: `C = 9c·m_min⁻²·ε⁻¹`. -/
theorem threshold_upper_of_master (h : MasterBound) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ mmin ε : ℝ, 0 < mmin → mmin ≤ 1/25 → 0 < ε →
      ∃ C : ℝ, HConst mmin ε C ∧ C ≤ c₂ * (mmin⁻¹ ^ 2 * ε⁻¹) := by
  obtain ⟨c, hc, H⟩ := h
  refine ⟨9 * c, by positivity, fun mmin ε hm hle he => ⟨9 * c * (mmin⁻¹ ^ 2 * ε⁻¹), ?_, le_refl _⟩⟩
  intro p p' hp hp' h1 h2
  have hb := H mmin hm hle p p' hp hp'
  have g0 := gdist_nonneg p p'
  have x0 := xyzDist_nonneg p p'
  have d0 := ddist_nonneg p p'
  have k := hdist_mul_le_frob he.le h1 h2
  have h3 := frobDist_le p p'
  have h5 : ε * hdist p p' ≤ 9 * (c * mmin⁻¹ ^ 2 * ddist p p') := by nlinarith
  have hh := hdist_nonneg p p'
  have hεne : ε ≠ 0 := he.ne'
  have : hdist p p' ≤ ε⁻¹ * (9 * (c * mmin⁻¹ ^ 2 * ddist p p')) := by
    rw [← div_eq_inv_mul, le_div_iff₀ he]; linarith
  calc hdist p p' ≤ ε⁻¹ * (9 * (c * mmin⁻¹ ^ 2 * ddist p p')) := this
    _ = 9 * c * (mmin⁻¹ ^ 2 * ε⁻¹) * ddist p p' := by ring

end

end GHUX.Activa
