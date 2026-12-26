/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.QuantumMechanics.SpeedLimit.GaussianFloor
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A time floor for a transmon driven through its charge

States are square-summable sequences over the charge `n : ℤ`. Without the Josephson term the
Hamiltonian `4 E_C n² + u(t) n` is diagonal, so the free propagator multiplies `ψ n` by a phase,
whatever the voltage `u`. The Josephson term `E_J cos φ = (E_J / 2) (shift + shift⁻¹)` is bounded by
`E_J`. The free orbit of `v` overlaps `t` by at most `c = ∑ |t n| |v n|`, hence reaching `t` from
`v` with overlap at least `1 - e` takes `E_J T ≥ arccos c - arccos (1 - e)`. The interaction picture
is a hypothesis, and so is the bound of the interaction. The state is differentiable in time, so
instantaneous kicks are not covered.

## Main results

* `QSL.ChargeFloor.arccos_sub_le_time`: floor from the overlap with the free image of the initial state
* `QSL.ChargeFloor.norm_inner_diagonal_le`: A diagonal phase never raises the overlap above `∑ |t n| |v n|`
* `QSL.ChargeFloor.charge_floor`: transmon floor, charge drive

## References

* K. Beauchard, J.-M. Coron, H. Teismann, *Minimal time for the bilinear control of Schrödinger
  equations*, Syst. Control Lett. 71 (2014) 1–6 (a minimal time for Gaussian initial states).
-/

@[expose] public section

noncomputable section

open QSL.Qudit QSL.FreeOrbit QSL.GaussianFloor Complex
open scoped ENNReal lp

namespace QSL.ChargeFloor

/-- **Floor from the overlap with the free image of the initial state.** -/
theorem arccos_sub_le_time {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J T : ℝ} (hJ : 0 ≤ J) (hT : 0 ≤ T) {A : ℝ → E → E} {ψ : ℝ → E} (h : Interaction J T A ψ)
    (G : E →ₗᵢ[ℂ] E) {t : E} (ht : ‖t‖ = 1) {c e : ℝ} (hc : ‖inner ℂ t (G (ψ 0))‖ ≤ c)
    (he : 1 - e ≤ ‖inner ℂ t (G (ψ T))‖) :
    Real.arccos c - Real.arccos (1 - e) ≤ J * T := by
  have hG : ∀ s, ‖G (ψ s)‖ = 1 := fun s => by rw [G.norm_map, h.norm_eq_one]
  have h3 := fsAngle_le_fsAngle_add_fsAngle ht (hG T) (hG 0)
  have h4 : fsAngle t (G (ψ T)) ≤ Real.arccos (1 - e) := Real.arccos_le_arccos he
  have h5 : fsAngle (G (ψ T)) (G (ψ 0)) = fsAngle (ψ 0) (ψ T) := by
    rw [fsAngle, G.inner_map_map, norm_inner_symm, fsAngle]
  have h6 : Real.arccos c ≤ fsAngle t (G (ψ 0)) := Real.arccos_le_arccos hc
  have h7 := h.fsAngle_le hJ hT
  linarith

/-- The charge space `ℓ²(ℤ)`. -/
abbrev Q := lp (fun _ : ℤ => ℂ) 2

lemma norm_inner_complex (z w : ℂ) : ‖inner ℂ z w‖ = ‖z‖ * ‖w‖ := by
  rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]

lemma summable_mul (t v : Q) : Summable fun n => ‖t n‖ * ‖v n‖ :=
  (lp.summable_inner (𝕜 := ℂ) t v).norm.congr fun n => norm_inner_complex (t n) (v n)

/-- **A diagonal phase never raises the overlap above `∑ |t n| |v n|`.** -/
theorem norm_inner_diagonal_le (t v w : Q) (θ : ℤ → ℝ)
    (hw : ∀ n, w n = cexp (θ n * I) * v n) :
    ‖inner ℂ t w‖ ≤ ∑' n, ‖t n‖ * ‖v n‖ := by
  have e : ∀ n, ‖inner ℂ (t n) (w n)‖ = ‖t n‖ * ‖v n‖ := by
    intro n
    rw [norm_inner_complex, hw, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [lp.inner_eq_tsum]
  have hs : Summable fun n => ‖inner ℂ (t n) (w n)‖ := by
    simp only [e]; exact summable_mul t v
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
  exact tsum_congr e

/-- **Transmon floor, charge drive.** The free propagator `G` at time `T` is diagonal in the
charge; nothing is assumed about the size of the voltage. -/
theorem charge_floor {EJ T : ℝ} (hJ : 0 ≤ EJ) (hT : 0 ≤ T) {A : ℝ → Q → Q} {ψ : ℝ → Q}
    (h : Interaction EJ T A ψ) (G : Q →ₗᵢ[ℂ] Q) (θ : ℤ → ℝ)
    (hG : ∀ v n, G v n = cexp (θ n * I) * v n) {t : Q} (ht : ‖t‖ = 1) {e : ℝ}
    (he : 1 - e ≤ ‖inner ℂ t (G (ψ T))‖) :
    Real.arccos (∑' n, ‖t n‖ * ‖ψ 0 n‖) - Real.arccos (1 - e) ≤ EJ * T :=
  arccos_sub_le_time hJ hT h G ht (norm_inner_diagonal_le t _ _ θ (hG _)) he

end QSL.ChargeFloor
