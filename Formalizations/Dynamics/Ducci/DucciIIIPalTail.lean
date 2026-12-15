/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Ducci III: closed form of the tails of the dyadic word recursion

Let `Q > 1`. If `P δ_h = 2 Q^(e-h) δ_e` for `h > e`, then
`∑_{h ≥ L} 2^(L-h-1) P δ_h = 2 Q^(e-L+1) / (2Q - 1) · δ_e` for `L > e`. For a bounded sequence `δ`
in a complete normed real space and `A_h = ∑_{j=c}^{h-1} Q^(j-h) δ_j`,
`∑_{h ≥ L} 2^(L-h-1) A_h = (1/(2Q-1)) (T_L + ∑_{j=c}^{L-1} Q^(j-L+1) δ_j)` with
`T_L = ∑_{h ≥ L} 2^(L-h-1) δ_h`. These are the two tail identities of the closure rule of the dyadic
word law; the restriction rules, the laws `δ_h` and the marginal formulas are not formalized.

## Main results

* `DucciIIIPalTail.tail_restricted`: the geometric tail of the restricted weights equals `2 Q^(e-L+1) / (2Q - 1) δ_e`
* `DucciIIIPalTail.tail_unrestricted`: the tail of the weighted partial sums equals `(1/(2Q-1)) (T_L + ∑_{j=c}^{L-1} Q^(j-L+1) δ_j)`

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; `thm:palabras`, equation `eq:palcola`.
-/

@[expose] public section

namespace DucciIIIPalTail

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Scalar identity behind the first line of the tail closure (`eq:palcola`): with
`r = 1 / (2 Q)`, `∑ (1/2)^(k+1) * (2 * Q^(-(m+1+k))) = 2 * Q^(-m) / (2 Q - 1)`. -/
theorem geom_coeff {Q : ℝ} (hQ : 1 < Q) (m : ℕ) :
    HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (2 * (Q ^ (m + 1 + k))⁻¹))
      (2 * (Q ^ m)⁻¹ / (2 * Q - 1)) := by
  have hQ0 : 0 < Q := by linarith
  have hr0 : 0 ≤ 1 / (2 * Q) := by positivity
  have hr1 : 1 / (2 * Q) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((Q ^ (m + 1))⁻¹)
  have hfun : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (2 * (Q ^ (m + 1 + k))⁻¹)) =
      fun k : ℕ => (Q ^ (m + 1))⁻¹ * (1 / (2 * Q)) ^ k := by
    funext k
    have hQk : Q ^ (m + 1 + k) = Q ^ (m + 1) * Q ^ k := pow_add _ _ _
    have hrk : (1 / (2 * Q)) ^ k = (1 / 2) ^ k * (Q ^ k)⁻¹ := by
      rw [one_div, mul_inv, mul_pow, inv_pow, inv_pow, one_div, inv_pow]
    rw [hQk, hrk, pow_succ, mul_inv]
    generalize (1 / 2 : ℝ) ^ k = x
    ring
  have hval : (Q ^ (m + 1))⁻¹ * (1 - 1 / (2 * Q))⁻¹ = 2 * (Q ^ m)⁻¹ / (2 * Q - 1) := by
    have h2 : (2 * Q - 1) ≠ 0 := by linarith
    have hQm : Q ^ (m + 1) = Q ^ m * Q := pow_succ _ _
    rw [hQm]
    field_simp
  rw [hfun]
  rwa [hval] at hg

/-- First line of `eq:palcola`: for `h > e` the restricted weight is
`P δ_h = 2 Q^(e-h) δ_e`, and then `∑_{h ≥ L} 2^(L-h-1) P δ_h = 2 Q^(e-L+1) / (2Q - 1) δ_e`. -/
theorem tail_restricted {Q : ℝ} (hQ : 1 < Q) {e L : ℕ} (hL : e < L) (δe : V) (Pδ : ℕ → V)
    (hP : ∀ h, e < h → Pδ h = (2 * (Q ^ (h - e))⁻¹) • δe) :
    HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) • Pδ (L + k))
      ((2 * (Q ^ (L - e - 1))⁻¹ / (2 * Q - 1)) • δe) := by
  obtain ⟨m, hm⟩ : ∃ m, L - e = m + 1 := ⟨L - e - 1, by omega⟩
  have hm' : L - e - 1 = m := by omega
  rw [hm']
  have h := (geom_coeff hQ m).smul_const δe
  convert h using 1
  funext k
  rw [hP (L + k) (by omega), smul_smul]
  have : L + k - e = m + 1 + k := by omega
  rw [this]

/-- The weighted partial sums `A_h = ∑_{j = c}^{h-1} Q^(j-h) δ_j` of the second line of
`eq:palcola`. -/
noncomputable def wsum (Q : ℝ) (c : ℕ) (δ : ℕ → V) (h : ℕ) : V :=
  ∑ j ∈ Finset.Ico c h, (Q ^ (h - j))⁻¹ • δ j

theorem wsum_succ {Q : ℝ} (hQ : 1 < Q) {c : ℕ} (δ : ℕ → V) {h : ℕ} (hch : c ≤ h) :
    wsum Q c δ (h + 1) = Q⁻¹ • (wsum Q c δ h + δ h) := by
  have hQ0 : Q ≠ 0 := by linarith
  unfold wsum
  rw [Finset.sum_Ico_succ_top hch, smul_add, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjh : j < h := (Finset.mem_Ico.mp hj).2
    have : h + 1 - j = (h - j) + 1 := by omega
    rw [this, smul_smul, pow_succ]
    congr 1
    field_simp
  · simp

theorem wsum_norm_le {Q : ℝ} (hQ : 1 < Q) {c : ℕ} (δ : ℕ → V) {C : ℝ}
    (hδ : ∀ j, ‖δ j‖ ≤ C) (h : ℕ) : ‖wsum Q c δ h‖ ≤ C / (Q - 1) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hδ 0)
  have hQ1 : 0 < Q - 1 := by linarith
  have hQ0 : 0 < Q := by linarith
  induction h with
  | zero => simp [wsum]; positivity
  | succ h ih =>
    by_cases hch : c ≤ h
    · rw [wsum_succ hQ δ hch, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hQ0]
      calc Q⁻¹ * ‖wsum Q c δ h + δ h‖
          ≤ Q⁻¹ * (C / (Q - 1) + C) := by
            gcongr
            exact (norm_add_le _ _).trans (add_le_add ih (hδ h))
        _ = C / (Q - 1) := by field_simp; ring
    · have : Finset.Ico c (h + 1) = ∅ := by
        ext x; simp; omega
      simp [wsum, this]; positivity

/-- Second line of `eq:palcola`: with `A_h = ∑_{j=c}^{h-1} Q^(j-h) δ_j` and `D = 2Q - 1`,
`∑_{h ≥ L} 2^(L-h-1) A_h = (1/D) (T_L + ∑_{j=c}^{L-1} Q^(j-L+1) δ_j)` where
`T_L = ∑_{h ≥ L} 2^(L-h-1) δ_h`. -/
theorem tail_unrestricted [CompleteSpace V] {Q : ℝ} (hQ : 1 < Q) {c L : ℕ} (hcL : c ≤ L)
    (δ : ℕ → V) {C : ℝ} (hδ : ∀ j, ‖δ j‖ ≤ C) :
    HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) •
        ∑ j ∈ Finset.Ico c (L + k), (Q ^ (L + k - j))⁻¹ • δ j)
      ((1 / (2 * Q - 1)) • ((∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) • δ (L + k)) +
        ∑ j ∈ Finset.Ico c L, (Q ^ (L - 1 - j))⁻¹ • δ j)) := by
  have hQ0 : 0 < Q := by linarith
  have hD : 2 * Q - 1 ≠ 0 := by linarith
  have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) :=
    (summable_geometric_two.mul_right (1 / 2 : ℝ)).congr (fun k => (pow_succ _ _).symm)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hδ 0)
  have hsT : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) • δ (L + k)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => C * (1 / 2 : ℝ) ^ (k + 1))
      (hgeo.mul_left C) fun k => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (1 / 2 : ℝ) ^ (k + 1) * ‖δ (L + k)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * C := by
          gcongr; exact hδ _
      _ = C * (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hsA : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) • wsum Q c δ (L + k)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => C / (Q - 1) * (1 / 2 : ℝ) ^ (k + 1))
      (hgeo.mul_left _) fun k => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (1 / 2 : ℝ) ^ (k + 1) * ‖wsum Q c δ (L + k)‖
        ≤ (1 / 2 : ℝ) ^ (k + 1) * (C / (Q - 1)) := by
          gcongr; exact wsum_norm_le hQ δ hδ _
      _ = C / (Q - 1) * (1 / 2 : ℝ) ^ (k + 1) := by ring
  set U := ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) • wsum Q c δ (L + k) with hU
  set T := ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) • δ (L + k) with hT
  set a := wsum Q c δ L with ha
  -- shifted series
  have hshift : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1 + 1) • wsum Q c δ (L + (k + 1)) =
      (1 / (2 * Q)) • ((1 / 2 : ℝ) ^ (k + 1) • wsum Q c δ (L + k) +
        (1 / 2 : ℝ) ^ (k + 1) • δ (L + k)) := by
    intro k
    rw [← add_assoc L k 1, wsum_succ hQ δ (by omega), smul_smul, ← smul_add, smul_smul]
    congr 1
    field_simp
    ring
  have hrec : U = (1 / 2 : ℝ) • a + (1 / (2 * Q)) • (U + T) := by
    have h0 : U = (1 / 2 : ℝ) ^ (0 + 1) • wsum Q c δ (L + 0) +
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1 + 1) • wsum Q c δ (L + (k + 1)) :=
      hsA.tsum_eq_zero_add
    have h1 : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1 + 1) • wsum Q c δ (L + (k + 1))) =
        (1 / (2 * Q)) • (U + T) := by
      rw [tsum_congr hshift, (hsA.add hsT).tsum_const_smul, hsA.tsum_add hsT]
    have e0 : (1 / 2 : ℝ) ^ (0 + 1) • wsum Q c δ (L + 0) = (1 / 2 : ℝ) • a := by
      simp [ha]
    rw [h1, e0] at h0
    exact h0
  have hsolve : U = (1 / (2 * Q - 1)) • (T + Q • a) := by
    have h2 : (2 * Q - 1) • U = T + Q • a := by
      have h3 : (2 * Q) • U = (2 * Q) • ((1 / 2 : ℝ) • a + (1 / (2 * Q)) • (U + T)) := by
        rw [← hrec]
      rw [smul_add, smul_smul, smul_smul] at h3
      have e1 : 2 * Q * (1 / 2 : ℝ) = Q := by ring
      have e2 : 2 * Q * (1 / (2 * Q)) = 1 := by field_simp
      rw [e1, e2, one_smul] at h3
      rw [sub_smul, one_smul, h3]
      abel
    rw [← h2, smul_smul, one_div, inv_mul_cancel₀ hD, one_smul]
  have hQa : Q • a = ∑ j ∈ Finset.Ico c L, (Q ^ (L - 1 - j))⁻¹ • δ j := by
    rw [ha]
    unfold wsum
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjL : j < L := (Finset.mem_Ico.mp hj).2
    have : L - j = (L - 1 - j) + 1 := by omega
    rw [this, smul_smul, pow_succ]
    congr 1
    field_simp
  have hmain : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) • wsum Q c δ (L + k))
      ((1 / (2 * Q - 1)) • (T + ∑ j ∈ Finset.Ico c L, (Q ^ (L - 1 - j))⁻¹ • δ j)) := by
    rw [← hQa, ← hsolve]
    exact hsA.hasSum
  exact hmain

end DucciIIIPalTail
