/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.QuantumMechanics.SpeedLimit.ChargeFloor

/-!
# The Josephson term as an operator on `ℓ²(ℤ)`

On `ℓ²(ℤ)` the Josephson term is `E_J cos φ = (E_J / 2) (shift + shift⁻¹)`, and the free propagator
at time `t` multiplies the amplitude of charge `n` by a phase `exp (i θ(t, n))`, with `θ` arbitrary.
Both are built here, and the bound `E_J` is proved. From `ψ(0)`, reaching `t` with overlap at least
`1 - e` takes `E_J T ≥ arccos (∑ |t n| |ψ(0) n|) - arccos (1 - e)`. The sign of the cosine does not
matter: adding `π n` to `θ` reverses it. The equation of motion is taken in the interaction picture;
the passage to it is a hypothesis. The state is differentiable in time, so instantaneous kicks are
not covered.

## Main results

* `QSL.JosephsonFloor.norm_cosOp_le`: `‖J (U + U⁻¹) v / 2‖ ≤ J ‖v‖` for a unitary `U`
* `QSL.JosephsonFloor.conj_symm`: a symmetric term stays symmetric in the interaction picture of any unitary `G`
* `QSL.JosephsonFloor.josephson_apply`: the Josephson term acts by `(E_J / 2) (v (n + 1) + v (n - 1))`
* `QSL.JosephsonFloor.transmon_floor`: transmon floor, charge drive

## References

* K. Beauchard, J.-M. Coron, H. Teismann, *Minimal time for the bilinear control of Schrödinger
  equations*, Syst. Control Lett. 71 (2014) 1–6 (a minimal time for Gaussian initial states).
-/

@[expose] public section

noncomputable section

open QSL.Qudit QSL.GaussianFloor QSL.ChargeFloor Complex
open scoped ENNReal lp

namespace QSL.JosephsonFloor

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `J (U + U⁻¹) / 2` for a unitary `U`. -/
def cosOp (J : ℝ) (U : E ≃ₗᵢ[ℂ] E) (v : E) : E := ((J / 2 : ℝ) : ℂ) • (U v + U.symm v)

theorem cosOp_symm (J : ℝ) (U : E ≃ₗᵢ[ℂ] E) (u v : E) :
    inner ℂ (cosOp J U u) v = inner ℂ u (cosOp J U v) := by
  have h1 : inner ℂ (U u) v = inner ℂ u (U.symm v) := by
    rw [← U.inner_map_map u (U.symm v), U.apply_symm_apply]
  have h2 : inner ℂ (U.symm u) v = inner ℂ u (U v) := by
    rw [← U.inner_map_map (U.symm u) v, U.apply_symm_apply]
  rw [cosOp, cosOp, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, h1, h2,
    Complex.conj_ofReal, add_comm]

/-- `‖J (U + U⁻¹) v / 2‖ ≤ J ‖v‖` for a unitary `U`. -/
theorem norm_cosOp_le {J : ℝ} (hJ : 0 ≤ J) (U : E ≃ₗᵢ[ℂ] E) (v : E) :
    ‖cosOp J U v‖ ≤ J * ‖v‖ := by
  have h := norm_add_le (U v) (U.symm v)
  rw [U.norm_map, U.symm.norm_map] at h
  rw [cosOp, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc J / 2 * ‖U v + U.symm v‖ ≤ J / 2 * (‖v‖ + ‖v‖) := by gcongr
    _ = J * ‖v‖ := by ring

/-- A symmetric term stays symmetric in the interaction picture of any unitary `G`. -/
theorem conj_symm {C : E → E} (hC : ∀ u v, inner ℂ (C u) v = inner ℂ u (C v))
    (G : E ≃ₗᵢ[ℂ] E) (u v : E) :
    inner ℂ (G.symm (C (G u))) v = inner ℂ u (G.symm (C (G v))) := by
  rw [← G.inner_map_map, G.apply_symm_apply, hC, ← G.inner_map_map u, G.apply_symm_apply]

theorem norm_conj_le {C : E → E} {J : ℝ} (hC : ∀ v, ‖C v‖ ≤ J * ‖v‖)
    (G : E ≃ₗᵢ[ℂ] E) (v : E) : ‖G.symm (C (G v))‖ ≤ J * ‖v‖ := by
  rw [G.symm.norm_map]
  simpa using hC (G v)

end Abstract

lemma two_pos' : 0 < (2 : ℝ≥0∞).toReal := by norm_num

/-- Reindexing the charge by a bijection. -/
def reindex (e : ℤ ≃ ℤ) : Q ≃ₗᵢ[ℂ] Q where
  toFun v := ⟨fun n => v (e n), (memℓp_gen_iff two_pos').2
    (((memℓp_gen_iff two_pos').1 (lp.memℓp v)).comp_injective e.injective)⟩
  invFun v := ⟨fun n => v (e.symm n), (memℓp_gen_iff two_pos').2
    (((memℓp_gen_iff two_pos').1 (lp.memℓp v)).comp_injective e.symm.injective)⟩
  map_add' u v := by ext n; rfl
  map_smul' c v := by ext n; rfl
  left_inv v := by ext n; exact congrArg v (e.apply_symm_apply n)
  right_inv v := by ext n; exact congrArg v (e.symm_apply_apply n)
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow two_pos', lp.norm_eq_tsum_rpow two_pos']
    congr 1
    exact e.tsum_eq fun n => ‖v n‖ ^ (2 : ℝ≥0∞).toReal

lemma norm_phase (x : ℝ) (z : ℂ) : ‖cexp (x * I) * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma phase_cancel (x : ℝ) (z : ℂ) : cexp ((-x : ℝ) * I) * (cexp (x * I) * z) = z := by
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- The diagonal unitary `n ↦ exp (i θ n)`. -/
def diag (θ : ℤ → ℝ) : Q ≃ₗᵢ[ℂ] Q where
  toFun v := ⟨fun n => cexp (θ n * I) * v n, (memℓp_gen_iff two_pos').2 (by
    simpa only [norm_phase] using (memℓp_gen_iff two_pos').1 (lp.memℓp v))⟩
  invFun v := ⟨fun n => cexp ((-θ n : ℝ) * I) * v n, (memℓp_gen_iff two_pos').2 (by
    simpa only [norm_phase] using (memℓp_gen_iff two_pos').1 (lp.memℓp v))⟩
  map_add' u v := by ext n; exact mul_add _ _ _
  map_smul' c v := by ext n; exact mul_left_comm _ _ _
  left_inv v := by ext n; exact phase_cancel (θ n) (v n)
  right_inv v := by
    ext n
    have := phase_cancel (-θ n) (v n)
    rwa [neg_neg] at this
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow two_pos', lp.norm_eq_tsum_rpow two_pos']
    congr 1
    exact tsum_congr fun n => congrArg (· ^ (2 : ℝ≥0∞).toReal) (norm_phase (θ n) (v n))

/-- The Josephson term `E_J cos φ`. -/
def josephson (EJ : ℝ) : Q → Q := cosOp EJ (reindex (Equiv.addRight 1))

/-- Its matrix elements: `(E_J / 2) (v (n + 1) + v (n - 1))`. -/
theorem josephson_apply (EJ : ℝ) (v : Q) (n : ℤ) :
    josephson EJ v n = (EJ / 2 : ℝ) * (v (n + 1) + v (n - 1)) := rfl

/-- The Josephson term seen from the free evolution with phases `θ`. -/
def picture (EJ : ℝ) (θ : ℝ → ℤ → ℝ) (t : ℝ) (v : Q) : Q :=
  (diag (θ t)).symm (josephson EJ (diag (θ t) v))

/-- **Transmon floor, charge drive.** `θ t n` is the free phase; for the transmon it is
`-(4 E_C n² t + n ∫ u)`, for any voltage `u`. -/
theorem transmon_floor {EJ T : ℝ} (hJ : 0 ≤ EJ) (hT : 0 ≤ T) (θ : ℝ → ℤ → ℝ) {ψ : ℝ → Q}
    (h0 : ‖ψ 0‖ = 1) (hψ : ∀ t, HasDerivAt ψ (-(I • picture EJ θ t (ψ t))) t)
    {t : Q} (ht : ‖t‖ = 1) {e : ℝ} (he : 1 - e ≤ ‖inner ℂ t (diag (θ T) (ψ T))‖) :
    Real.arccos (∑' n, ‖t n‖ * ‖ψ 0 n‖) - Real.arccos (1 - e) ≤ EJ * T := by
  have h : Interaction EJ T (picture EJ θ) ψ :=
    ⟨fun t => conj_symm (cosOp_symm EJ _) (diag (θ t)),
      fun t => norm_conj_le (norm_cosOp_le hJ _) (diag (θ t)), hψ, h0⟩
  exact charge_floor hJ hT h (diag (θ T)).toLinearIsometry (θ T) (fun _ _ => rfl) ht he

end QSL.JosephsonFloor
