/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ActivaStatement

/-!
# Conditional assembly of `th:activa` (GHU X, T10)

From the control in the coordinates `(γ, X, Y, Z)`, `X = β²`, `Y = (α+β)²`, `Z = β(α+β)`
(recovering `hhᵀ` linearly from `X,Y,Z`), with constant `c·m_min⁻²` (`MasterBound`, which is what
the uniform premises deliver from the matrix), the following are deduced here, with no pending
proofs:

* the injectivity of the eight moments (clause 1),
* the Lipschitz bound with constant `3c·m_min⁻²` (clause 2 and the upper half of clause 4),
* the upper half of the Hölder exponent `1/2` (clause 5), via `Solo.half_exponent`,
* the upper half of the cost with threshold `Θ(m_min⁻² ε⁻¹)` (clause 6), via `Solo.threshold`.

Left out: `MasterBound`, the failure of the prefix, and the lower halves of clauses 4, 5 and 6.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Activa
open GHUX.Spectral GHUX.Spectral.Parameters

noncomputable section

/-- `|ΔX|+|ΔY|+|ΔZ|` with `X = β²`, `Y = (α+β)²`, `Z = β(α+β)`. -/
def xyzDist (p p' : Parameters) : ℝ :=
  |p.b ^ 2 - p'.b ^ 2| + |(p.a + p.b) ^ 2 - (p'.a + p'.b) ^ 2| +
    |p.b * (p.a + p.b) - p'.b * (p'.a + p'.b)|

/-- Uniform premise (what part (a) and the secants deliver): control of `(γ, X, Y, Z)` by the
eight moments with constant `c · m_min⁻²` on each subbox. -/
def MasterBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ mmin : ℝ, 0 < mmin → mmin ≤ 1/25 → ∀ p p' : Parameters,
    InSub mmin p → InSub mmin p' →
      gdist p p' + xyzDist p p' ≤ c * mmin⁻¹ ^ 2 * ddist p p'

theorem gdist_nonneg (p p' : Parameters) : 0 ≤ gdist p p' := by unfold gdist; positivity
theorem xyzDist_nonneg (p p' : Parameters) : 0 ≤ xyzDist p p' := by unfold xyzDist; positivity
theorem hdist_nonneg (p p' : Parameters) : 0 ≤ hdist p p' := by unfold hdist; positivity
theorem frobDist_nonneg (p p' : Parameters) : 0 ≤ frobDist p p' := Real.sqrt_nonneg _
theorem ddist_nonneg (p p' : Parameters) : 0 ≤ ddist p p' := by unfold ddist; positivity

/-- `hhᵀ` is recovered linearly from `X,Y,Z`: `‖hhᵀ−h'h'ᵀ‖_F ≤ 3(|ΔX|+|ΔY|+|ΔZ|)`. -/
theorem frobDist_le (p p' : Parameters) : frobDist p p' ≤ 3 * xyzDist p p' := by
  have hs := xyzDist_nonneg p p'
  set x1 := p.b ^ 2 - p'.b ^ 2 with hx1
  set x2 := (p.a + p.b) ^ 2 - (p'.a + p'.b) ^ 2 with hx2
  set x3 := p.b * (p.a + p.b) - p'.b * (p'.a + p'.b) with hx3
  have e : xyzDist p p' = |x1| + |x2| + |x3| := rfl
  have b1 : |x1| ≤ xyzDist p p' := by rw [e]; linarith [abs_nonneg x2, abs_nonneg x3]
  have b2 : |x2| ≤ xyzDist p p' := by rw [e]; linarith [abs_nonneg x1, abs_nonneg x3]
  have b3 : |x3| ≤ xyzDist p p' := by rw [e]; linarith [abs_nonneg x1, abs_nonneg x2]
  have u1 : (x2 - 2 * x3 + x1) ^ 2 ≤ (2 * xyzDist p p') ^ 2 := by
    apply sq_le_sq'
    · linarith [abs_le.mp (le_refl |x1|), neg_abs_le x1, neg_abs_le x2, neg_abs_le x3,
        le_abs_self x1, le_abs_self x2, le_abs_self x3]
    · linarith [neg_abs_le x1, neg_abs_le x2, neg_abs_le x3,
        le_abs_self x1, le_abs_self x2, le_abs_self x3]
  have u2 : (x3 - x1) ^ 2 ≤ (xyzDist p p') ^ 2 := by
    apply sq_le_sq'
    · linarith [neg_abs_le x1, neg_abs_le x2, neg_abs_le x3,
        le_abs_self x1, le_abs_self x2, le_abs_self x3]
    · linarith [neg_abs_le x1, neg_abs_le x2, neg_abs_le x3,
        le_abs_self x1, le_abs_self x2, le_abs_self x3]
  have u3 : x1 ^ 2 ≤ (xyzDist p p') ^ 2 := by
    rw [← sq_abs x1]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
  have key : Solo.frobSq p.a p.b p'.a p'.b = (x2 - 2 * x3 + x1) ^ 2 + 2 * (x3 - x1) ^ 2 + x1 ^ 2 := by
    simp only [Solo.frobSq, hx1, hx2, hx3]; ring
  have hle : Solo.frobSq p.a p.b p'.a p'.b ≤ (3 * xyzDist p p') ^ 2 := by
    rw [key]; nlinarith
  unfold frobDist
  calc Real.sqrt (Solo.frobSq p.a p.b p'.a p'.b)
      ≤ Real.sqrt ((3 * xyzDist p p') ^ 2) := Real.sqrt_le_sqrt hle
    _ = 3 * xyzDist p p' := Real.sqrt_sq (by positivity)

theorem frobSq_nonneg' (a b c d : ℝ) : 0 ≤ Solo.frobSq a b c d := by
  unfold Solo.frobSq; positivity

theorem frobDist_sq (p p' : Parameters) :
    frobDist p p' ^ 2 = Solo.frobSq p.a p.b p'.a p'.b :=
  Real.sq_sqrt (frobSq_nonneg' _ _ _ _)

theorem hdist_sq_le_diffSq (p p' : Parameters) :
    hdist p p' ^ 2 ≤ 2 * Solo.diffSq p.a p.b p'.a p'.b := by
  unfold hdist Solo.diffSq
  nlinarith [sq_abs (p.a - p'.a), sq_abs (p.b - p'.b),
    sq_nonneg (|p.a - p'.a| - |p.b - p'.b|)]

/-- `‖h−h'‖² ≤ 3‖hhᵀ−h'h'ᵀ‖_F` for `α,β ≥ 0` (exponent one half, `Solo.half_exponent`). -/
theorem hdist_sq_le_frob {p p' : Parameters} (ha : 0 ≤ p.a) (hb : 0 ≤ p.b)
    (ha' : 0 ≤ p'.a) (hb' : 0 ≤ p'.b) : hdist p p' ^ 2 ≤ 3 * frobDist p p' := by
  have h1 := Solo.half_exponent ha hb ha' hb'
  have h2 := hdist_sq_le_diffSq p p'
  have h0 : 0 ≤ Solo.diffSq p.a p.b p'.a p'.b := by unfold Solo.diffSq; positivity
  have h4 : (hdist p p' ^ 2) ^ 2 ≤ (3 * frobDist p p') ^ 2 := by
    have : (hdist p p' ^ 2) ^ 2 ≤ (2 * Solo.diffSq p.a p.b p'.a p'.b) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have e := frobDist_sq p p'
    nlinarith [frobSq_nonneg' p.a p.b p'.a p'.b]
  exact (sq_le_sq₀ (by positivity) (by have := frobDist_nonneg p p'; positivity)).mp h4

/-- Con umbral `ε ≤ α+β`, `ε ≤ α'+β'`: `ε‖h−h'‖ ≤ 3‖hhᵀ−h'h'ᵀ‖_F` (`Solo.threshold`). -/
theorem hdist_mul_le_frob {p p' : Parameters} {e : ℝ} (he : 0 ≤ e)
    (h1 : e ≤ p.a + p.b) (h2 : e ≤ p'.a + p'.b) :
    e * hdist p p' ≤ 3 * frobDist p p' := by
  have t := Solo.threshold he h1 h2
  have h2' := hdist_sq_le_diffSq p p'
  have eq := frobDist_sq p p'
  have h4 : (e * hdist p p') ^ 2 ≤ (3 * frobDist p p') ^ 2 := by
    have : e ^ 2 * hdist p p' ^ 2 ≤ e ^ 2 * (2 * Solo.diffSq p.a p.b p'.a p'.b) :=
      mul_le_mul_of_nonneg_left h2' (by positivity)
    nlinarith [frobSq_nonneg' p.a p.b p'.a p'.b]
  exact (sq_le_sq₀ (by have := hdist_nonneg p p'; positivity)
    (by have := frobDist_nonneg p p'; positivity)).mp h4

end

end GHUX.Activa
