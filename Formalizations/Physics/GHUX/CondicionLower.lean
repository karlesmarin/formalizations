/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.CondicionMasses
public import Formalizations.Physics.GHUX.CondicionRational

/-!
# Lower bound of `th:condicion` (GHU X, T7, H2): from the rational data to the masses

One passes to GeV (`pX`, `pY`: `f` multiplied by 1000, and `data k` by `1000^k`), it is proved
that the curves lie in the box for `0 < s ≤ 10⁻⁵` (`pX_box`, `pY_box`), that the thirteen
coefficients differ by `O(s³)` (`data_diff_cubic`, from `diff_k` of `CondicionRational`), and with
`masses_perturb` that the masses differ by `O(s³)` (`masses_diff_cubic`). The separation of `q`
and `exact_reconstruction` give the quotient.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open Finset

namespace GHUX.Condicion
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

/-- Curve `X_s` with `f` in GeV. -/
def pX (s : ℝ) : Parameters := { curveX s with f := 1000 * (curveX s).f }

/-- Curve `Y_s` with `f` in GeV. -/
def pY (s : ℝ) : Parameters := { curveY s with f := 1000 * (curveY s).f }

theorem data_scale (p : Parameters) (c : ℝ) (k : ℕ) :
    ({ p with f := c * p.f } : Parameters).data k = c ^ k * p.data k := by
  show (c * p.f) ^ k * raw p.A p.center k = c ^ k * (p.f ^ k * raw p.A p.center k)
  rw [mul_pow]; ring

theorem data_diff_scale (s : ℝ) (k : ℕ) :
    (pX s).data k - (pY s).data k = 1000 ^ k * ((curveX s).data k - (curveY s).data k) := by
  unfold pX pY
  rw [data_scale, data_scale]; ring

theorem bound_cont {G : ℝ → ℝ} (h : Continuous G) : ∃ C : ℝ, ∀ s ∈ Set.Icc (0:ℝ) 1, |G s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn h.continuousOn
  exact ⟨C, fun s hs => by simpa using hC s hs⟩

theorem bound_step {s g C : ℝ} (hs : 0 ≤ s) (h : |g| ≤ C) : |s ^ 3 * g| ≤ C * s ^ 3 := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hs 3), mul_comm]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hs 3)

theorem diff_all : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (k ≤ 13 → ∀ s ∈ Set.Icc (0:ℝ) 1,
    |(curveX s).data k - (curveY s).data k| ≤ C * s ^ 3) := by
  intro k
  by_cases hk : k ≤ 13
  swap
  · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  interval_cases k
  · refine ⟨0, le_rfl, fun _ s _ => ?_⟩
    rw [data_zero, data_zero]; simp
  · obtain ⟨C, hC⟩ := bound_cont (G := G1) (by unfold G1; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_1]; exact bound_step hs.1 (hC s hs)⟩
  · obtain ⟨C, hC⟩ := bound_cont (G := G2) (by unfold G2; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_2]; exact bound_step hs.1 (hC s hs)⟩
  · obtain ⟨C, hC⟩ := bound_cont (G := G3) (by unfold G3; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_3]; exact bound_step hs.1 (hC s hs)⟩
  · obtain ⟨C, hC⟩ := bound_cont (G := G4) (by unfold G4; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_4]; exact bound_step hs.1 (hC s hs)⟩
  · obtain ⟨C, hC⟩ := bound_cont (G := G5) (by unfold G5; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_5]; exact bound_step hs.1 (hC s hs)⟩
  · obtain ⟨C, hC⟩ := bound_cont (G := G6) (by unfold G6; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_6]; exact bound_step hs.1 (hC s hs)⟩
  · obtain ⟨C, hC⟩ := bound_cont (G := G7) (by unfold G7; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_7]; exact bound_step hs.1 (hC s hs)⟩
  · obtain ⟨C, hC⟩ := bound_cont (G := G8) (by unfold G8; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_8]; exact bound_step hs.1 (hC s hs)⟩
  · obtain ⟨C, hC⟩ := bound_cont (G := G9) (by unfold G9; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_9]; exact bound_step hs.1 (hC s hs)⟩
  · obtain ⟨C, hC⟩ := bound_cont (G := G10) (by unfold G10; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_10]; exact bound_step hs.1 (hC s hs)⟩
  · obtain ⟨C, hC⟩ := bound_cont (G := G11) (by unfold G11; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_11]; exact bound_step hs.1 (hC s hs)⟩
  · obtain ⟨C, hC⟩ := bound_cont (G := G12) (by unfold G12; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_12]; exact bound_step hs.1 (hC s hs)⟩
  · obtain ⟨C, hC⟩ := bound_cont (G := G13) (by unfold G13; fun_prop)
    exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp)), fun _ s hs => by rw [diff_13]; exact bound_step hs.1 (hC s hs)⟩

theorem data_diff_cubic : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ k ≤ 13,
    |(pX s).data k - (pY s).data k| ≤ C * s ^ 3 := by
  choose C hC0 hC using diff_all
  refine ⟨1000 ^ 13 * ∑ k ∈ range 14, C k, mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hC0 j), fun s hs k hk => ?_⟩
  rw [data_diff_scale, abs_mul, abs_of_nonneg (by positivity)]
  have h1 := hC k hk s hs
  have h2 : C k ≤ ∑ k ∈ range 14, C k :=
    Finset.single_le_sum (f := C) (fun j _ => hC0 j) (Finset.mem_range.mpr (by omega))
  have h3 : (1000:ℝ) ^ k ≤ 1000 ^ 13 := pow_le_pow_right₀ (by norm_num) hk
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs.1 3
  have h4 : 0 ≤ C k := hC0 k
  calc 1000 ^ k * |(curveX s).data k - (curveY s).data k| ≤ 1000 ^ k * (C k * s ^ 3) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 1000 ^ 13 * (C k * s ^ 3) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ ≤ 1000 ^ 13 * ((∑ k ∈ range 14, C k) * s ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right h2 hs3
    _ = _ := by ring

theorem sqrt_xi4_le : √(1300208850815 / 95935840128 : ℝ) ≤ 4 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

theorem sqrt_xi5_le : √(2053596205241 / 152897745204 : ℝ) ≤ 4 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

theorem pX_box {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 100000) : Box (pX s) := by
  have hs2 : s ^ 2 ≤ 1 / 10 ^ 10 := by nlinarith
  have hs2' : 0 ≤ s ^ 2 := sq_nonneg s
  have hm : s * √(1300208850815 / 95935840128 : ℝ) ≤ s * 4 :=
    mul_le_mul_of_nonneg_left sqrt_xi4_le h0.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [pX, curveX, Set.mem_Icc]
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · exact ⟨by positivity, by linarith⟩
  · constructor <;> linarith
  · constructor <;> linarith

theorem pY_box {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 100000) : Box (pY s) := by
  have hm : s * √(2053596205241 / 152897745204 : ℝ) ≤ s * 4 :=
    mul_le_mul_of_nonneg_left sqrt_xi5_le h0.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [pY, curveY, Set.mem_Icc]
  · constructor <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num
  · exact ⟨by positivity, by linarith⟩
  · constructor <;> linarith
  · constructor <;> linarith

theorem pX_s (s : ℝ) : (pX s).s = s := by
  simp only [Parameters.s, pX, curveX]; ring

theorem pY_s (s : ℝ) : (pY s).s = s := by
  simp only [Parameters.s, pY, curveY]; ring

theorem coords_q_sep {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 100000) :
    1 / 24 ≤ ‖coords (pX s) - coords (pY s)‖ := by
  have hs2 : s ^ 2 ≤ 1 / 10 ^ 10 := by nlinarith
  have h := norm_le_pi_norm (coords (pX s) - coords (pY s)) 2
  refine le_trans ?_ h
  simp only [coords, pX, pY, curveX, curveY, Pi.sub_apply, Real.norm_eq_abs]
  simp
  refine le_trans ?_ (neg_le_abs _)
  nlinarith [sq_nonneg s]

theorem masses_diff_cubic : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ ε₀ →
    ‖massVec (pY s) - massVec (pX s)‖ ≤ C * s ^ 3 := by
  obtain ⟨ε₁, hε₁, K, hK, HP⟩ := masses_perturb
  obtain ⟨C₁, hC₁, HD⟩ := data_diff_cubic
  refine ⟨min (1 / 100000) (ε₁ / (C₁ + 1)), lt_min (by norm_num) (by positivity),
    K * (C₁ + 1), by positivity, fun s h0 hs => ?_⟩
  have hs1 : s ≤ 1 / 100000 := hs.trans (min_le_left _ _)
  have hs2 : s ≤ ε₁ / (C₁ + 1) := hs.trans (min_le_right _ _)
  have hs3 : s ^ 3 ≤ s := by
    have : s ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsm : C₁ * s ^ 3 ≤ ε₁ := by
    have h1 : C₁ * s ^ 3 ≤ (C₁ + 1) * s := by nlinarith
    have h2 : (C₁ + 1) * s ≤ ε₁ := by
      rw [le_div_iff₀ (by positivity)] at hs2; linarith
    linarith
  have hb := HP (pX s) (pY s) (pX_box h0 hs1) (pY_box h0 hs1) (C₁ * s ^ 3) (by positivity) hsm
    (fun k hk => by
      rw [abs_sub_comm]
      exact HD s ⟨h0.le, by linarith⟩ k hk)
  calc ‖massVec (pY s) - massVec (pX s)‖ ≤ K * (C₁ * s ^ 3) := hb
    _ ≤ K * (C₁ + 1) * s ^ 3 := by
      have : 0 ≤ K * s ^ 3 := by positivity
      nlinarith

/-- Lower bound of `Θ(ε⁻³)`. -/
theorem condicion_lower_proof :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ p q : Parameters, Box p ∧ Box q ∧ p.s = ε ∧ q.s = ε ∧
        0 < ‖massVec p - massVec q‖ ∧
        c * (ε⁻¹) ^ 3 ≤ ‖coords p - coords q‖ / ‖massVec p - massVec q‖ := by
  obtain ⟨ε₀, hε₀, C, hC, H⟩ := masses_diff_cubic
  refine ⟨min ε₀ (1 / 100000), lt_min hε₀ (by norm_num), 1 / (24 * C), by positivity,
    fun ε hε hεe => ?_⟩
  have h1 : ε ≤ ε₀ := hεe.trans (min_le_left _ _)
  have h2 : ε ≤ 1 / 100000 := hεe.trans (min_le_right _ _)
  have hbx := pX_box hε h2
  have hby := pY_box hε h2
  have hsx := pX_s ε
  have hcq := coords_q_sep hε h2
  have hne : massVec (pX ε) ≠ massVec (pY ε) := by
    intro heq
    have hp : pX ε = pY ε := by
      apply exact_reconstruction hbx hby (by rw [hsx]; exact hε)
      rw [spectrum_eq hbx, spectrum_eq hby]
      exact congrArg _ (congrArg _ heq)
    rw [hp] at hcq
    simp at hcq
    linarith
  have hD : 0 < ‖massVec (pX ε) - massVec (pY ε)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨pX ε, pY ε, hbx, hby, hsx, pY_s ε, hD, ?_⟩
  have hup : ‖massVec (pX ε) - massVec (pY ε)‖ ≤ C * ε ^ 3 := by
    rw [norm_sub_rev]; exact H ε hε h1
  calc 1 / (24 * C) * (ε⁻¹) ^ 3 = (1 / 24) / (C * ε ^ 3) := by field_simp
    _ ≤ (1 / 24) / ‖massVec (pX ε) - massVec (pY ε)‖ :=
        div_le_div_of_nonneg_left (by norm_num) hD hup
    _ ≤ _ := div_le_div_of_nonneg_right hcq hD.le

end

end GHUX.Condicion
