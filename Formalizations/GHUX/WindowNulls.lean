/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# GHU X: null directions of two windows

For A, B > 0 and complex zj, zk, the real binary form A|zj s - rho|^2 - B|zk s - rho|^2 has a
nontrivial real zero if and only if (A Im zj - B Im zk)^2 <= A B |zj - zk|^2. Only this algebraic
criterion is formalized; the passage to infinitely many indistinguishable pairs and the bi-Lipschitz
case are not.

## Main results

* `ghux_nulos_form`: nontrivial real zero of the binary window form iff the discriminant inequality holds

## References

* C. Marín, *Neutrino Masses and Majorana Phases in a Five-Site Inverse Seesaw*, Zenodo (2026), doi:10.5281/zenodo.25189922, `co:nulos-ventanas`.
-/

@[expose] public section

lemma ghux_aux_binary_zero_iff (a b c : ℝ) :
    (∃ s ρ : ℝ, (s ≠ 0 ∨ ρ ≠ 0) ∧
      a * s ^ 2 + 2 * b * s * ρ + c * ρ ^ 2 = 0) ↔
      0 ≤ b ^ 2 - a * c := by
  constructor
  · rintro ⟨s, ρ, hnz, hq⟩
    by_cases hs : s = 0
    · have hρ : ρ ≠ 0 := hnz.resolve_left (fun h => h hs)
      have hcρ : c * ρ ^ 2 = 0 := by simpa [hs] using hq
      have hc : c = 0 :=
        (mul_eq_zero.mp hcρ).resolve_right (pow_ne_zero 2 hρ)
      simpa [hc] using sq_nonneg b
    · have hid : (b * s + c * ρ) ^ 2 = (b ^ 2 - a * c) * s ^ 2 := by
        calc
          (b * s + c * ρ) ^ 2 =
              c * (a * s ^ 2 + 2 * b * s * ρ + c * ρ ^ 2) +
                (b ^ 2 - a * c) * s ^ 2 := by ring
          _ = (b ^ 2 - a * c) * s ^ 2 := by rw [hq]; ring
      by_contra hd
      have hneg : (b ^ 2 - a * c) * s ^ 2 < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge hd) (sq_pos_of_ne_zero hs)
      nlinarith only [hid, hneg, sq_nonneg (b * s + c * ρ)]
  · intro hd
    by_cases ha : a = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
    · refine ⟨-b + Real.sqrt (b ^ 2 - a * c), a, Or.inr ha, ?_⟩
      calc
        a * (-b + Real.sqrt (b ^ 2 - a * c)) ^ 2 +
            2 * b * (-b + Real.sqrt (b ^ 2 - a * c)) * a + c * a ^ 2 =
            a * ((Real.sqrt (b ^ 2 - a * c)) ^ 2 - (b ^ 2 - a * c)) := by ring
        _ = 0 := by rw [Real.sq_sqrt hd]; ring

theorem ghux_nulos_form (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (zj zk : ℂ) :
    (∃ s ρ : ℝ, (s ≠ 0 ∨ ρ ≠ 0) ∧
        A * Complex.normSq (zj * (s : ℂ) - (ρ : ℂ)) =
          B * Complex.normSq (zk * (s : ℂ) - (ρ : ℂ))) ↔
      (A * zj.im - B * zk.im) ^ 2 ≤ A * B * Complex.normSq (zj - zk) := by
  have _hA := hA
  have _hB := hB
  let a :=A * Complex.normSq zj - B * Complex.normSq zk
  let b := -(A * zj.re - B * zk.re)
  let c := A - B
  have hform (s ρ : ℝ) :
      A * Complex.normSq (zj * (s : ℂ) - (ρ : ℂ)) -
          B * Complex.normSq (zk * (s : ℂ) - (ρ : ℂ)) =
        a * s ^ 2 + 2 * b * s * ρ + c * ρ ^ 2 := by
    dsimp only [a, b, c]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hdisc : b ^ 2 - a * c =
      A * B * Complex.normSq (zj - zk) - (A * zj.im - B * zk.im) ^ 2 := by
    dsimp only [a, b, c]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  constructor
  · rintro ⟨s, ρ, hnz, heq⟩
    have hq : a * s ^ 2 + 2 * b * s * ρ + c * ρ ^ 2 = 0 := by
      rw [← hform s ρ]
      exact sub_eq_zero.mpr heq
    have hd := (ghux_aux_binary_zero_iff a b c).mp ⟨s, ρ, hnz, hq⟩
    rw [hdisc] at hd
    linarith
  · intro heq
    have hd : 0 ≤ b ^ 2 - a * c := by rw [hdisc]; linarith
    obtain ⟨s, ρ, hnz, hq⟩ := (ghux_aux_binary_zero_iff a b c).mpr hd
    refine ⟨s, ρ, hnz, sub_eq_zero.mp ?_⟩
    rw [hform s ρ]
    exact hq
