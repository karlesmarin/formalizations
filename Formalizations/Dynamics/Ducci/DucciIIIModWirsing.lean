/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ducci III: the Gamma moment and a logarithmic sum for the Wirsing argument

For `ρ > 0` and `j ∈ ℕ`, the integral over `(0, 1)` of `t ^ j * (-log t) ^ (ρ - 1)` equals
`Γ(ρ) / (j + 1) ^ ρ`. For `X ≥ 1`, the sum of `log (X / m)` over `1 ≤ m ≤ ⌊X⌋` is at most `X`. These
are two elementary steps of the Wirsing-type argument; the rest of the lemma is not formalized.

## Main results

* `V451.ducci3_wirsing_moment`: the Gamma moment of `t ^ j` against `(-log t) ^ (ρ - 1)` on `(0, 1)`
* `V451.ducci3_log_sum_le`: the sum of `log (X / m)` over `m ≤ X` is at most `X`

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; Lemma `lem:modwirsing`.
-/

@[expose] public section

open MeasureTheory
open scoped Classical

noncomputable section
namespace V451

theorem ducci3_aux_exp_neg_substitution (f : ℝ → ℝ) :
    (∫ t in Set.Ioo (0 : ℝ) 1, f t) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * f (Real.exp (-x)) := by
  have himage :
      (fun x : ℝ => Real.exp (-x)) '' Set.Ioi (0 : ℝ) = Set.Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Real.exp_pos _, ?_⟩
      rw [Real.exp_lt_one_iff]
      exact neg_neg_of_pos hx
    · intro ht
      refine ⟨-Real.log t, ?_, ?_⟩
      · exact neg_pos.mpr (Real.log_neg ht.1 ht.2)
      · simpa only [neg_neg] using Real.exp_log ht.1
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => Real.exp (-x))
        (-Real.exp (-x)) (Set.Ioi (0 : ℝ)) x := by
    intro x hx
    simpa using (((hasDerivAt_id x).neg).exp.hasDerivWithinAt)
  have hinj : Set.InjOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    exact neg_injective (Real.exp_injective hxy)
  have h := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj f
  rw [himage] at h
  simpa only [abs_neg, Real.abs_exp, smul_eq_mul] using h

theorem ducci3_aux_wirsing_moment_Ioi {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ),
      x ^ (ρ - 1) * Real.exp (-(((j : ℝ) + 1) * x))) =
      Real.Gamma ρ / ((j : ℝ) + 1) ^ ρ := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hρ (by positivity)]
  rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow]
  ring

theorem ducci3_wirsing_moment {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ j * (-Real.log t) ^ (ρ - 1) =
      Real.Gamma ρ / ((j : ℝ) + 1) ^ ρ := by
  rw [ducci3_aux_exp_neg_substitution]
  calc
    _ = ∫ x in Set.Ioi (0 : ℝ),
        x ^ (ρ - 1) * Real.exp (-(((j : ℝ) + 1) * x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [Real.log_exp, neg_neg]
      rw [← Real.exp_nat_mul]
      rw [show -(((j : ℝ) + 1) * x) = -x + (j : ℝ) * (-x) by ring,
        Real.exp_add]
      ring
    _ = _ := ducci3_aux_wirsing_moment_Ioi hρ j

theorem ducci3_aux_sum_log_lower (n : ℕ) :
    ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 (n + 1), Real.log m := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos
        (div_pos (show 0 < ((n : ℝ) + 1) + 1 by positivity) hn)
      rw [Real.log_div (by positivity) hn.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hn.le
      have hdiv : ((n : ℝ) + 1) *
          ((((n : ℝ) + 1) + 1) / ((n : ℝ) + 1) - 1) = 1 := by
        field_simp [hn.ne']
        ring
      rw [hdiv] at hmul
      norm_num only [Nat.cast_succ, Nat.cast_add, Nat.cast_one] at *
      nlinarith

theorem ducci3_aux_log_sum_bound (X : ℝ) (hX : 0 < X) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 (n + 1), Real.log (X / m) ≤ X - 1 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hsum :
      (∑ m ∈ Finset.Icc 1 (n + 1), Real.log (X / m)) =
        ((n : ℝ) + 1) * Real.log X -
          ∑ m ∈ Finset.Icc 1 (n + 1), Real.log m := by
    calc
      _ = ∑ m ∈ Finset.Icc 1 (n + 1),
          (Real.log X - Real.log m) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hmpos : 0 < (m : ℝ) := by
          exact_mod_cast (show 0 < m by
            have := (Finset.mem_Icc.mp hm).1
            omega)
        exact Real.log_div hX.ne' hmpos.ne'
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hX hn)
  rw [Real.log_div hX.ne' hn.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hn.le
  have hdiv : ((n : ℝ) + 1) * (X / ((n : ℝ) + 1) - 1) =
      X - ((n : ℝ) + 1) := by
    field_simp [hn.ne']
  rw [hdiv] at hmul
  rw [hsum]
  have hfac := ducci3_aux_sum_log_lower n
  nlinarith

theorem ducci3_log_sum_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, Real.log (X / m) ≤ X := by
  cases hN : ⌊X⌋₊ with
  | zero =>
      simpa using (show (0 : ℝ) ≤ X by linarith)
  | succ n =>
      exact (ducci3_aux_log_sum_bound X (by linarith) n).trans (by linarith)

end V451
