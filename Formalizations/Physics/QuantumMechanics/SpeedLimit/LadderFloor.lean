/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.QuantumMechanics.SpeedLimit.ChargeFloor
public import Formalizations.Physics.QuantumMechanics.SpeedLimit.GaussianFloor
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A time floor for a harmonic ladder with a bounded correction

The energies are `ω n + g n` with `g` bounded and the drive is linear, of any amplitude. The free
part (harmonic plus drive) maps coherent states to coherent states, and the first level overlaps a
coherent state by at most `e^{-1/2}`. A constant can be taken from `g`, so the speed is half its
oscillation: starting from a coherent state, reaching the first level with overlap at least `1 - e`
takes `D T ≥ arccos (e^{-1/2}) - arccos (1 - e)` with `D = osc g / 2`. The passage to the
interaction picture and the invariance of coherent states under the free part are hypotheses. The
state is differentiable in time, so instantaneous kicks are not covered. A Kerr term is not bounded,
so this does not apply to it.

## Main results

* `QSL.LadderFloor.fsAngle_le_of_sub_scalar`: only the distance of the generator to the scalars counts
* `QSL.LadderFloor.norm_diagonal_sub_le`: if `g` stays within `D` of `m`, so does its operator
* `QSL.LadderFloor.norm_inner_level1_le`: the first level overlaps a coherent state by at most `e^{-1/2}`
* `QSL.LadderFloor.ladder_floor`: floor for a bounded correction of the harmonic ladder
* `QSL.LadderFloor.step_floor`: every level from `n = 2` on shifted by `δ`, coherent start: `|δ| T ≥ 2 (arccos (e^{-1/2}) - arccos (1 - e))`

## References

* K. Beauchard, J.-M. Coron, H. Teismann, *Minimal time for the bilinear control of Schrödinger
  equations*, Syst. Control Lett. 71 (2014) 1–6 (a minimal time for Gaussian initial states).
-/

@[expose] public section

noncomputable section

open QSL.Qudit QSL.FreeOrbit QSL.GaussianFloor Complex
open scoped ENNReal lp

namespace QSL.LadderFloor

section Shift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Only the distance of the generator to the scalars counts.** -/
theorem fsAngle_le_of_sub_scalar {D T m : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T) {A : ℝ → E →ₗ[ℂ] E}
    {ψ : ℝ → E} (symm : ∀ t u v, inner ℂ (A t u) v = inner ℂ u (A t v))
    (bound : ∀ t v, ‖A t v - (m : ℂ) • v‖ ≤ D * ‖v‖)
    (deriv : ∀ t, HasDerivAt ψ (-(I • A t (ψ t))) t) (init : ‖ψ 0‖ = 1) :
    fsAngle (ψ 0) (ψ T) ≤ D * T := by
  let c : ℝ → ℂ := fun t => cexp ((m * t : ℝ) * I)
  have hc : ∀ t, HasDerivAt c (c t * (m * I)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => ((m * t : ℝ) : ℂ) * I) (m * I) t := by
      have := ((hasDerivAt_id t).const_mul m).ofReal_comp.mul_const I
      simpa using this
    exact h1.cexp
  have h : Interaction D T (fun t v => A t v - (m : ℂ) • v) (fun t => c t • ψ t) := by
    refine ⟨fun t u v => ?_, bound, fun t => ?_, ?_⟩
    · rw [inner_sub_left, inner_sub_right, symm, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
    · convert (hc t).smul (deriv t) using 1
      rw [map_smul]
      module
    · simp [c, init]
  have h1 := h.fsAngle_le hD hT
  have h2 : fsAngle (c 0 • ψ 0) (c T • ψ T) = fsAngle (ψ 0) (ψ T) := by
    have hn : ∀ t, ‖c t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
    rw [fsAngle, fsAngle, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
      RCLike.norm_conj, hn, hn, one_mul, one_mul]
  exact h2 ▸ h1

end Shift

/-- The space `ℓ²(ℕ)` of the ladder. -/
abbrev L := lp (fun _ : ℕ => ℂ) 2

lemma two_pos' : 0 < (2 : ℝ≥0∞).toReal := by norm_num

/-- A diagonal term `g`, bounded by `M`. -/
def diagonal (g : ℕ → ℝ) (M : ℝ) (hg : ∀ n, |g n| ≤ M) : L →ₗ[ℂ] L where
  toFun v := ⟨fun n => (g n : ℂ) * v n, by
    refine (lp.memℓp ((M : ℂ) • v)).mono' fun n => ?_
    have e : ((M : ℂ) • v) n = (M : ℂ) * v n := rfl
    rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((hg n).trans (le_abs_self M)) (norm_nonneg _)⟩
  map_add' u v := by ext n; exact mul_add _ _ _
  map_smul' c v := by ext n; exact mul_left_comm _ _ _

lemma diagonal_apply (g : ℕ → ℝ) (M : ℝ) (hg : ∀ n, |g n| ≤ M) (v : L) (n : ℕ) :
    diagonal g M hg v n = (g n : ℂ) * v n := rfl

theorem diagonal_symm (g : ℕ → ℝ) (M : ℝ) (hg : ∀ n, |g n| ≤ M) (u v : L) :
    inner ℂ (diagonal g M hg u) v = inner ℂ u (diagonal g M hg v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [diagonal_apply, diagonal_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  ring

/-- If `g` stays within `D` of `m`, so does its operator. -/
theorem norm_diagonal_sub_le {g : ℕ → ℝ} {M : ℝ} (hg : ∀ n, |g n| ≤ M) {m D : ℝ} (hD : 0 ≤ D)
    (h : ∀ n, |g n - m| ≤ D) (v : L) : ‖diagonal g M hg v - (m : ℂ) • v‖ ≤ D * ‖v‖ := by
  have hD' : ‖(D : ℂ) • v‖ = D * ‖v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hD]
  rw [← hD']
  refine lp.norm_mono (by norm_num) fun n => ?_
  have e : (diagonal g M hg v - (m : ℂ) • v) n = ((g n - m : ℝ) : ℂ) * v n := by
    change (g n : ℂ) * v n - (m : ℂ) * v n = _
    push_cast; ring
  have e' : ((D : ℂ) • v) n = (D : ℂ) * v n := rfl
  rw [e, e', norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hD]
  exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)

/-- Coherent states, with a phase: `w n = c e^{-|α|²/2} αⁿ / √n!`. -/
def coherent : Set L :=
  {w | ∃ c α : ℂ, ‖c‖ = 1 ∧
    ∀ n, w n = c * (Real.exp (-‖α‖ ^ 2 / 2) : ℝ) * α ^ n / (Real.sqrt n.factorial : ℝ)}

/-- The first excited level. -/
def level1 : L := lp.single 2 1 (1 : ℂ)

lemma norm_level1 : ‖level1‖ = 1 := by
  rw [level1, lp.norm_single (by norm_num)]
  simp

/-- **The first level overlaps a coherent state by at most `e^{-1/2}`.** -/
theorem norm_inner_level1_le {w : L} (hw : w ∈ coherent) :
    ‖inner ℂ level1 w‖ ≤ Real.exp (-1 / 2) := by
  obtain ⟨c, α, hc, h⟩ := hw
  rw [level1, lp.inner_single_left, RCLike.inner_apply, h 1, map_one, mul_one, pow_one,
    norm_div, norm_mul, norm_mul, hc, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
    norm_one, div_one, one_mul, mul_comm]
  exact mul_exp_neg_sq_le ‖α‖

/-- **Floor for a bounded correction of the harmonic ladder.** `G t` is the propagator of the
harmonic part with its linear drive, and `g` stays within `D` of a constant `m`. -/
theorem ladder_floor {g : ℕ → ℝ} {M : ℝ} (hg : ∀ n, |g n| ≤ M) {m D T : ℝ} (hD : 0 ≤ D)
    (h : ∀ n, |g n - m| ≤ D) (hT : 0 ≤ T) (G : ℝ → L ≃ₗᵢ[ℂ] L) {ψ : ℝ → L} (h0 : ‖ψ 0‖ = 1)
    (hψ : ∀ t, HasDerivAt ψ (-(I • (G t).symm (diagonal g M hg (G t (ψ t))))) t)
    (hG : G T (ψ 0) ∈ coherent) {e : ℝ} (he : 1 - e ≤ ‖inner ℂ level1 (G T (ψ T))‖) :
    Real.arccos (Real.exp (-1 / 2)) - Real.arccos (1 - e) ≤ D * T := by
  let A : ℝ → L →ₗ[ℂ] L := fun t =>
    (G t).symm.toLinearEquiv.toLinearMap ∘ₗ diagonal g M hg ∘ₗ (G t).toLinearEquiv.toLinearMap
  have hA : ∀ t v, A t v = (G t).symm (diagonal g M hg (G t v)) := fun _ _ => rfl
  have h7 : fsAngle (ψ 0) (ψ T) ≤ D * T := by
    refine fsAngle_le_of_sub_scalar (A := A) (m := m) hD hT (fun t u v => ?_) (fun t v => ?_)
      hψ h0
    · rw [hA, hA, ← (G t).inner_map_map, (G t).apply_symm_apply, diagonal_symm,
        ← (G t).inner_map_map u, (G t).apply_symm_apply]
    · have e1 : A t v - (m : ℂ) • v
          = (G t).symm (diagonal g M hg (G t v) - (m : ℂ) • G t v) := by
        rw [map_sub, map_smul, (G t).symm_apply_apply, hA]
      rw [e1, (G t).symm.norm_map]
      simpa using norm_diagonal_sub_le hg hD h (G t v)
  have hn : ‖ψ T‖ = 1 := by
    have : Interaction M T (fun t v => A t v) ψ := by
      refine ⟨fun t u v => ?_, fun t v => ?_, hψ, h0⟩
      · rw [hA, hA, ← (G t).inner_map_map, (G t).apply_symm_apply, diagonal_symm,
          ← (G t).inner_map_map u, (G t).apply_symm_apply]
      · have hM : 0 ≤ M := (abs_nonneg _).trans (hg 0)
        have := norm_diagonal_sub_le hg hM (m := 0) (by simpa using hg) (G t v)
        rw [hA, (G t).symm.norm_map]
        simpa using this
    exact this.norm_eq_one T
  have h3 := fsAngle_le_fsAngle_add_fsAngle norm_level1
    (show ‖G T (ψ T)‖ = 1 by simpa using hn) (show ‖G T (ψ 0)‖ = 1 by simpa using h0)
  have h4 : fsAngle level1 (G T (ψ T)) ≤ Real.arccos (1 - e) := Real.arccos_le_arccos he
  have h5 : fsAngle (G T (ψ T)) (G T (ψ 0)) = fsAngle (ψ 0) (ψ T) := by
    rw [fsAngle, (G T).inner_map_map, norm_inner_symm, fsAngle]
  have h6 : Real.arccos (Real.exp (-1 / 2)) ≤ fsAngle level1 (G T (ψ 0)) :=
    Real.arccos_le_arccos (norm_inner_level1_le hG)
  linarith

/-- The correction that moves every level from the second on by `δ`. -/
def step (δ : ℝ) (n : ℕ) : ℝ := if 2 ≤ n then δ else 0

lemma abs_step_le (δ : ℝ) (n : ℕ) : |step δ n| ≤ |δ| := by
  unfold step; split_ifs <;> simp

lemma abs_step_sub_le (δ : ℝ) (n : ℕ) : |step δ n - δ / 2| ≤ |δ| / 2 := by
  unfold step
  split_ifs
  · rw [sub_half, abs_div, abs_two]
  · rw [zero_sub, abs_neg, abs_div, abs_two]

/-- **Anharmonicity `δ`, bounded ladder**: `|δ| T ≥ 2 (arccos (e^{-1/2}) - arccos (1 - e))`. -/
theorem step_floor (δ : ℝ) {T : ℝ} (hT : 0 ≤ T) (G : ℝ → L ≃ₗᵢ[ℂ] L) {ψ : ℝ → L}
    (h0 : ‖ψ 0‖ = 1)
    (hψ : ∀ t, HasDerivAt ψ
      (-(I • (G t).symm (diagonal (step δ) |δ| (abs_step_le δ) (G t (ψ t))))) t)
    (hG : G T (ψ 0) ∈ coherent) {e : ℝ} (he : 1 - e ≤ ‖inner ℂ level1 (G T (ψ T))‖) :
    2 * (Real.arccos (Real.exp (-1 / 2)) - Real.arccos (1 - e)) ≤ |δ| * T := by
  have := ladder_floor (abs_step_le δ) (by positivity) (abs_step_sub_le δ) hT G h0 hψ hG he
  linarith

end QSL.LadderFloor
