/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Transformers: continuous and discrete mass quantiles of the power family

For the density proportional to d^(-g) on [1,N], N > 1, and 0 < f < 1, the f-mass quantile in [1,N]
exists, is unique and equals [(1-f)+f N^(1-g)]^(1/(1-g)) for g != 1 and N^f for g = 1. On the
counting measure on {1,...,N} the partial sums increase strictly and the first index whose partial
sum reaches f times the total exists and is unique, and lies in [1,N]. The large-N asymptotics after
the theorem and the numerical table are not formalized.

## Main results

* `TransformersKVWindow.mass_eq`: closed form of the integral of d^(-g) over [1,D]
* `TransformersKVWindow.continuous_quantile`: existence, uniqueness and formula of the continuous quantile in [1,N]
* `TransformersKVWindow.pSum_strictMono`: strict growth of the partial sums
* `TransformersKVWindow.discrete_quantile`: existence and uniqueness of the first index reaching the mass
* `TransformersKVWindow.discrete_quantile_mem`: the discrete quantile lies in [1,N]

## References

* C. Marin, Transformers attend, part I (blueprint transformers-attend-I-full), Theorem thm:kv_window (finite continuous mass window).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TransformersKVWindow

open intervalIntegral

/-- The mass of the density `d^(-g)` on `[1, D]`. -/
noncomputable def mass (g D : ℝ) : ℝ := ∫ x in (1 : ℝ)..D, x ^ (-g)

/-- The continuous quantile formula `D_{f,c}`. -/
noncomputable def Dfc (g f N : ℝ) : ℝ :=
  if g = 1 then N ^ f else ((1 - f) + f * N ^ (1 - g)) ^ (1 / (1 - g))

/-- Closed form of the mass for `D ≥ 1`. -/
theorem mass_eq {g D : ℝ} (hD : 1 ≤ D) :
    mass g D = if g = 1 then Real.log D else (D ^ (1 - g) - 1) / (1 - g) := by
  unfold mass
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) D := by
    rw [Set.uIcc_of_le hD]
    intro h; linarith [h.1]
  split_ifs with hg
  · subst hg
    have : (fun x : ℝ => x ^ (-(1 : ℝ))) = fun x => x⁻¹ := by
      funext x; rw [Real.rpow_neg_one]
    rw [this, integral_inv_of_pos one_pos (by linarith)]
    simp [div_one]
  · have := integral_rpow (a := (1 : ℝ)) (b := D) (r := -g)
      (Or.inr ⟨by intro h; apply hg; linarith, h0⟩)
    rw [this]
    have e : -g + 1 = 1 - g := by ring
    rw [e, Real.one_rpow]

/-- The continuous quantile: for `N > 1`, `0 < f < 1` there is a unique `D ∈ [1, N]` with
`∫₁ᴰ d^(-g) = f ∫₁ᴺ d^(-g)`, and it equals `Dfc g f N`. -/
theorem continuous_quantile (g f N : ℝ) (hN : 1 < N) (hf0 : 0 < f) (hf1 : f < 1) :
    ((1 ≤ Dfc g f N ∧ Dfc g f N ≤ N) ∧ mass g (Dfc g f N) = f * mass g N) ∧
      ∀ D : ℝ, (1 ≤ D ∧ D ≤ N) → mass g D = f * mass g N → D = Dfc g f N := by
  have hN1 : 1 ≤ N := hN.le
  by_cases hg : g = 1
  · subst hg
    unfold Dfc
    simp only [ite_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact Real.one_le_rpow hN1 hf0.le
    · calc N ^ f ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hf1.le
        _ = N := Real.rpow_one N
    · have hpos : 0 < N ^ f := Real.rpow_pos_of_pos (by linarith) f
      rw [mass_eq (Real.one_le_rpow hN1 hf0.le), mass_eq hN1]
      simp only [ite_true]
      rw [Real.log_rpow (by linarith)]
    · rintro D ⟨hD1, hDN⟩ hm
      rw [mass_eq hD1, mass_eq hN1] at hm
      simp only [ite_true] at hm
      have hDpos : 0 < D := by linarith
      calc D = Real.exp (Real.log D) := (Real.exp_log hDpos).symm
        _ = Real.exp (f * Real.log N) := by rw [hm]
        _ = N ^ f := by rw [Real.rpow_def_of_pos (by linarith)]; ring_nf
  · have hg' : 1 - g ≠ 0 := fun h => hg (by linarith)
    unfold Dfc
    simp only [hg, ite_false]
    set b : ℝ := (1 - f) + f * N ^ (1 - g) with hb
    have hNp : 0 < N ^ (1 - g) := Real.rpow_pos_of_pos (by linarith) _
    have hbpos : 0 < b := by rw [hb]; nlinarith
    set D : ℝ := b ^ (1 / (1 - g)) with hDdef
    have hDpos : 0 < D := Real.rpow_pos_of_pos hbpos _
    have hDg : D ^ (1 - g) = b := by
      rw [hDdef, ← Real.rpow_mul hbpos.le, one_div, inv_mul_cancel₀ hg', Real.rpow_one]
    -- 1 ≤ D ≤ N, by cases on the sign of 1 - g
    have hrange : 1 ≤ D ∧ D ≤ N := by
      rcases lt_or_gt_of_ne hg' with hneg | hpos
      · -- 1 - g < 0 : N^(1-g) ≤ 1
        have hNle : N ^ (1 - g) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 hneg.le
        have hb1 : b ≤ 1 := by rw [hb]; nlinarith
        have hbN : N ^ (1 - g) ≤ b := by rw [hb]; nlinarith
        constructor
        · by_contra h
          push Not at h
          have : 1 < D ^ (1 - g) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hDpos h hneg
          linarith
        · by_contra h
          push Not at h
          have : D ^ (1 - g) < N ^ (1 - g) :=
            Real.rpow_lt_rpow_of_neg (by linarith) h hneg
          linarith
      · have hN1' : 1 ≤ N ^ (1 - g) := Real.one_le_rpow hN1 hpos.le
        have hb1 : 1 ≤ b := by rw [hb]; nlinarith
        have hbN : b ≤ N ^ (1 - g) := by rw [hb]; nlinarith
        constructor
        · by_contra h
          push Not at h
          have : D ^ (1 - g) < 1 := Real.rpow_lt_one hDpos.le h hpos
          linarith
        · by_contra h
          push Not at h
          have : N ^ (1 - g) < D ^ (1 - g) :=
            Real.rpow_lt_rpow (by linarith) h hpos
          linarith
    refine ⟨⟨hrange, ?_⟩, ?_⟩
    · rw [mass_eq hrange.1, mass_eq hN1]
      simp only [hg, ite_false]
      rw [hDg, hb]
      field_simp
      ring
    · rintro D' ⟨hD1, hDN⟩ hm
      rw [mass_eq hD1, mass_eq hN1] at hm
      simp only [hg, ite_false] at hm
      have h1 : D' ^ (1 - g) = b := by
        rw [hb]
        field_simp at hm
        linarith
      have hD'pos : 0 < D' := by linarith
      calc D' = (D' ^ (1 - g)) ^ (1 / (1 - g)) := by
            rw [← Real.rpow_mul hD'pos.le, mul_one_div_cancel hg', Real.rpow_one]
        _ = D := by rw [h1]

/-- Partial sums of the counting-measure mass `∑_{d=1}^k d^(-g)`. -/
noncomputable def pSum (g : ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 k, ((d : ℕ) : ℝ) ^ (-g)

theorem pSum_succ (g : ℝ) (k : ℕ) :
    pSum g (k + 1) = pSum g k + ((k + 1 : ℕ) : ℝ) ^ (-g) := by
  unfold pSum
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- The pSum sums increase strictly. -/
theorem pSum_strictMono (g : ℝ) : StrictMono (pSum g) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [pSum_succ]
  have : 0 < ((k + 1 : ℕ) : ℝ) ^ (-g) := Real.rpow_pos_of_pos (by positivity) _
  linarith

theorem pSum_zero (g : ℝ) : pSum g 0 = 0 := by simp [pSum]

/-- The discrete quantile: for an integer `N ≥ 1` and `0 < f < 1` there is exactly one `k` which is
the first index whose pSum sum reaches `f` times the total. -/
theorem discrete_quantile (g f : ℝ) (N : ℕ) (hN : 1 ≤ N) (_hf0 : 0 < f) (hf1 : f < 1) :
    ∃! k : ℕ, f * pSum g N ≤ pSum g k ∧ ∀ j < k, pSum g j < f * pSum g N := by
  have hmono := pSum_strictMono g
  have hP1 : 0 < pSum g N := by
    have := hmono (show 0 < N by omega)
    rwa [pSum_zero] at this
  have hlt : f * pSum g N < pSum g N := by nlinarith
  have hex : ∃ k, f * pSum g N ≤ pSum g k := ⟨N, hlt.le⟩
  classical
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun j hj => ?_⟩, ?_⟩
  · exact not_le.mp (Nat.find_min hex hj)
  · rintro k ⟨hk, hmin⟩
    apply le_antisymm
    · by_contra h
      push Not at h
      exact absurd (hmin _ h) (not_lt.mpr (Nat.find_spec hex))
    · exact Nat.find_min' hex hk

/-- The discrete quantile lies in `[1, N]`. -/
theorem discrete_quantile_mem (g f : ℝ) (N : ℕ) (hN : 1 ≤ N) (hf0 : 0 < f) (hf1 : f < 1)
    (k : ℕ) (hk : f * pSum g N ≤ pSum g k) (hmin : ∀ j < k, pSum g j < f * pSum g N) :
    1 ≤ k ∧ k ≤ N := by
  have hmono := pSum_strictMono g
  have hP1 : 0 < pSum g N := by
    have := hmono (show 0 < N by omega)
    rwa [pSum_zero] at this
  have hlt : f * pSum g N < pSum g N := by nlinarith
  constructor
  · by_contra h
    have : k = 0 := by omega
    subst this
    rw [pSum_zero] at hk
    nlinarith
  · by_contra h
    push Not at h
    have := hmin N h
    linarith

end TransformersKVWindow
