/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Coefficients of an active channel

Obtains the strict order of u, k and k/u by maximizing a complex quadratic form. The direction is
nonzero and the finite sterile block is given in Takagi coordinates.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX

open Finset
open scoped ComplexConjugate

/-- Sterile masses in Takagi coordinates and a fixed nonzero active direction. -/
structure Channel (ι : Type*) where
  b : ι → ℝ
  v : ι → ℂ
  b_nonneg : ∀ i, 0 ≤ b i
  active : ∃ i, v i ≠ 0

namespace Channel

variable {ι : Type*} [Fintype ι] (c : Channel ι)

/-- Coefficient of the diagonal entry in the reduced resolvent. -/
def u (s : ℝ) : ℝ := ∑ i, ‖c.v i‖ ^ 2 / (s + c.b i ^ 2)

/-- Complex off-diagonal coefficient, using the square and not the squared norm. -/
def g (s : ℝ) : ℂ := ∑ i, ((c.b i / (s + c.b i ^ 2) : ℝ) : ℂ) * c.v i ^ 2

/-- Square of κ in the paper. -/
def k (s : ℝ) : ℝ := c.u s ^ 2 + ‖c.g s‖ ^ 2 / s

/-- Common quadratic denominator in the coupling parameter y. -/
def den (s y : ℝ) : ℝ := 1 + 2 * c.u s * y + c.k s * y ^ 2

/-- Active response in reduced form. -/
def response (s y : ℝ) : ℝ := 1 - (1 + y * c.u s) / c.den s y

/-- Complex amplitude in reduced form, including the zero-coupling endpoint. -/
def amp (s y : ℝ) : ℂ := -(y : ℂ) * conj (c.g s) / ((s * c.den s y : ℝ) : ℂ)

/-- Coupling exchanged with y by a single modulus measurement. -/
def dual (s y : ℝ) : ℝ := 1 / (c.k s * y)

variable {s t y : ℝ}

theorem u_pos (hs : 0 < s) : 0 < c.u s := by
  obtain ⟨i, hi⟩ := c.active
  have hv := norm_pos_iff.mpr hi
  exact sum_pos' (fun j _ => by positivity) ⟨i, mem_univ _, by positivity⟩

theorem k_pos (hs : 0 < s) : 0 < c.k s := by
  have hu := c.u_pos hs
  unfold k
  positivity

theorem den_pos (hs : 0 < s) (hy : 0 ≤ y) : 0 < c.den s y := by
  have hu := c.u_pos hs
  have hk := c.k_pos hs
  unfold den
  positivity

theorem den_eq (s y : ℝ) :
    c.den s y = (1 + y * c.u s) ^ 2 + y ^ 2 * (‖c.g s‖ ^ 2 / s) := by
  unfold den k
  ring

theorem dual_pos (hs : 0 < s) (hy : 0 < y) : 0 < c.dual s y :=
  one_div_pos.mpr (mul_pos (c.k_pos hs) hy)

theorem amp_norm (hs : 0 < s) (hy : 0 ≤ y) :
    ‖c.amp s y‖ = y * ‖c.g s‖ / (s * c.den s y) := by
  unfold amp
  rw [Complex.norm_div, Complex.norm_mul, norm_neg, Complex.norm_of_nonneg hy,
    Complex.norm_conj, Complex.norm_of_nonneg (mul_pos hs (c.den_pos hs hy)).le]

theorem u_strictAnti (hs : 0 < s) (hst : s < t) : c.u t < c.u s := by
  obtain ⟨i, hi⟩ := c.active
  unfold u
  refine sum_lt_sum (fun j _ => div_le_div_of_nonneg_left (sq_nonneg _)
    (by positivity) (add_le_add_left hst.le _)) ⟨i, mem_univ _, ?_⟩
  exact div_lt_div_of_pos_left (pow_pos (norm_pos_iff.mpr hi) 2)
    (by positivity) (add_lt_add_left hst _)

/- A variational formula avoids any assumption about the spectrum of the full
matrix. For a fixed complex p every summand before the subtraction is decreasing. -/
def trial (s : ℝ) (p : ℂ) : ℝ :=
  (∑ i, ‖c.v i + (c.b i : ℂ) * conj (c.v i) * p‖ ^ 2 / (s + c.b i ^ 2))
    - ‖p‖ ^ 2 * ∑ i, ‖c.v i‖ ^ 2

private theorem trial_term (a : ℝ) (v p : ℂ) (hs : 0 < s) :
    ‖v + (a : ℂ) * conj v * p‖ ^ 2 / (s + a ^ 2) - ‖p‖ ^ 2 * ‖v‖ ^ 2 =
      ‖v‖ ^ 2 / (s + a ^ 2) + 2 * ((((a / (s + a ^ 2) : ℝ) : ℂ) * v ^ 2) * conj p).re -
        s * (‖v‖ ^ 2 / (s + a ^ 2)) * ‖p‖ ^ 2 := by
  have hx : v * conj ((a : ℂ) * conj v * p) = (a : ℂ) * (v ^ 2 * conj p) := by
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  rw [Complex.sq_norm, Complex.normSq_add, hx, Complex.re_ofReal_mul,
    Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_conj,
    mul_assoc (((a / (s + a ^ 2) : ℝ) : ℂ)) (v ^ 2) (conj p), Complex.re_ofReal_mul,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  field_simp
  ring

private theorem trial_eq (hs : 0 < s) (p : ℂ) :
    c.trial s p = c.u s + 2 * (c.g s * conj p).re - s * c.u s * ‖p‖ ^ 2 := by
  unfold trial u g
  simp only [mul_sum, sum_mul, Complex.re_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => trial_term (c.b i) (c.v i) p hs

private theorem square_gap (hs : 0 < s) (p : ℂ) :
    c.trial s p = c.k s / c.u s -
      ‖c.g s - ((s * c.u s : ℝ) : ℂ) * p‖ ^ 2 / (s * c.u s) := by
  have hu := c.u_pos hs
  have hx : c.g s * conj (((s * c.u s : ℝ) : ℂ) * p) =
      ((s * c.u s : ℝ) : ℂ) * (c.g s * conj p) := by
    rw [map_mul, Complex.conj_ofReal, mul_left_comm]
  rw [c.trial_eq hs, Complex.sq_norm (c.g s - _), Complex.normSq_sub, hx,
    Complex.re_ofReal_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  unfold k
  field_simp
  ring

/-- Variational identity in the exact normalization of the paper. -/
theorem variational (hs : 0 < s) (p : ℂ) :
    (∑ i, ‖c.v i + (c.b i : ℂ) * conj (c.v i) * p‖ ^ 2 / (s + c.b i ^ 2))
      - (∑ i, ‖c.v i‖ ^ 2) * ‖p‖ ^ 2 =
    c.k s / c.u s - s * c.u s * ‖p - c.g s / ((s * c.u s : ℝ) : ℂ)‖ ^ 2 := by
  have hu := c.u_pos hs
  have hn := Complex.ofReal_ne_zero.mpr (mul_pos hs hu).ne'
  have e : c.g s - ((s * c.u s : ℝ) : ℂ) * p =
      -(((s * c.u s : ℝ) : ℂ) * (p - c.g s / ((s * c.u s : ℝ) : ℂ))) := by
    rw [mul_sub, mul_div_cancel₀ _ hn]
    ring
  rw [mul_comm (∑ i, ‖c.v i‖ ^ 2), ← trial, c.square_gap hs, e, norm_neg,
    Complex.norm_mul, Complex.norm_of_nonneg (mul_pos hs hu).le, mul_pow]
  field_simp

/-- The order needed for ratios of intensities. It holds even at a zero of g. -/
theorem k_div_u_strictAnti (hs : 0 < s) (hst : s < t) :
    c.k t / c.u t < c.k s / c.u s := by
  have ht := hs.trans hst
  have hut := c.u_pos ht
  let p := c.g t / ((t * c.u t : ℝ) : ℂ)
  have he : c.trial t p = c.k t / c.u t := by
    have hn : ((t * c.u t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos ht hut).ne'
    rw [c.square_gap ht, show ((t * c.u t : ℝ) : ℂ) * p = c.g t from mul_div_cancel₀ _ hn,
      sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
  have htrial : 0 < c.trial t p := he.symm ▸ div_pos (c.k_pos ht) hut
  have hsum : 0 < ∑ i,
      ‖c.v i + (c.b i : ℂ) * conj (c.v i) * p‖ ^ 2 / (t + c.b i ^ 2) := by
    have hbase : 0 ≤ ‖p‖ ^ 2 * ∑ i, ‖c.v i‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    exact lt_of_le_of_lt hbase (sub_pos.mp htrial)
  obtain ⟨i, hi, hpos⟩ := (sum_pos_iff_of_nonneg (fun _ _ => by positivity)).mp hsum
  rw [← he]
  calc
    _ < c.trial s p := by
      unfold trial
      rw [sub_lt_sub_iff_right]
      exact sum_lt_sum (fun j _ => div_le_div_of_nonneg_left (sq_nonneg _)
        (by positivity) (add_le_add_left hst.le _)) ⟨i, hi, div_lt_div_of_pos_left
          ((div_pos_iff_of_pos_right (by positivity)).mp hpos)
          (by positivity) (add_lt_add_left hst _)⟩
    _ ≤ _ := by
      rw [c.square_gap hs]
      exact sub_le_self _ (div_nonneg (sq_nonneg _) (mul_pos hs (c.u_pos hs)).le)

theorem k_cross (hs : 0 < s) (hst : s < t) :
    c.k t * c.u s < c.k s * c.u t :=
  (div_lt_div_iff₀ (c.u_pos (hs.trans hst)) (c.u_pos hs)).mp (c.k_div_u_strictAnti hs hst)

theorem k_strictAnti (hs : 0 < s) (hst : s < t) : c.k t < c.k s := by
  apply lt_of_mul_lt_mul_right _ (c.u_pos hs).le
  exact (c.k_cross hs hst).trans
    (mul_lt_mul_of_pos_left (c.u_strictAnti hs hst) (c.k_pos hs))

end Channel
end GHUX
