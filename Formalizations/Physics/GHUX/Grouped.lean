/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Loss when grouping spectral lines

Computes the excess of the response when a block is replaced by its center and bounds the
contribution of omitted lines for nonnegative weights and positive transfer.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX.Grouped

open Finset

/-- Per-pole contribution to the active spectral response, with squared mass x. -/
def kernel (s x : ℝ) : ℝ := x / (s + x)

/-- Two poles are replaced by one pole preserving total weight and first moment. -/
def mean (u v x y : ℝ) : ℝ := (u * x + v * y) / (u + v)

/-- Overestimate of the exact two-pole response caused by this replacement. -/
def excess (s u v x y : ℝ) : ℝ :=
  (u + v) * kernel s (mean u v x y) - u * kernel s x - v * kernel s y

variable {s u v x y : ℝ}

private theorem mean_nonneg (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ mean u v x y :=
  div_nonneg (add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)) (add_nonneg hu hv)

/-- Exact two-pole overestimate, without division by a weight that may vanish. -/
theorem excess_eq (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 < u + v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    excess s u v x y =
      u * v * s * (x - y) ^ 2 / ((u + v) * (s + x) * (s + y) * (s + mean u v x y)) := by
  have hz := mean_nonneg hu hv hx hy
  unfold excess kernel
  field_simp
  unfold mean
  field_simp
  ring

theorem excess_nonneg (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 < u + v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ excess s u v x y := by
  rw [excess_eq hs hu hv hw hx hy]
  have hz := mean_nonneg hu hv hx hy
  positivity

theorem excess_eq_zero_iff (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 < u + v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    excess s u v x y = 0 ↔ u = 0 ∨ v = 0 ∨ x = y := by
  rw [excess_eq hs hu hv hw hx hy]
  have hz := mean_nonneg hu hv hx hy
  have hd : 0 < (u + v) * (s + x) * (s + y) * (s + mean u v x y) := by positivity
  simp [div_eq_zero_iff, hd.ne', hs.ne', mul_eq_zero, sub_eq_zero, or_assoc]

/-- Retains the residue imbalance and the measured barycentre. -/
theorem excess_le_weighted (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 < u + v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    excess s u v x y ≤
      u * v * (√x - √y) ^ 2 / ((u + v) * (s + mean u v x y)) := by
  have hz := mean_nonneg hu hv hx hy
  have hxy : x - y = (√x - √y) * (√x + √y) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have key : s * (√x + √y) ^ 2 ≤ (s + x) * (s + y) := by
    have e : (s + x) * (s + y) - s * (√x + √y) ^ 2 = (s - √x * √y) ^ 2 := by
      conv_lhs =>
        arg 1
        rw [← Real.sq_sqrt hx, ← Real.sq_sqrt hy]
      ring
    rw [← sub_nonneg, e]
    exact sq_nonneg _
  rw [excess_eq hs hu hv hw hx hy, hxy, mul_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left key
    (show 0 ≤ u * v * (√x - √y) ^ 2 * (u + v) * (s + mean u v x y) by positivity)
  linarith only [h]

/-- Quadratic in the separation of masses, not in the separation of squared masses. -/
theorem excess_le (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 < u + v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    excess s u v x y ≤ (u + v) * (√x - √y) ^ 2 / (4 * s) := by
  have hz := mean_nonneg hu hv hx hy
  apply (excess_le_weighted hs hu hv hw hx hy).trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h : 4 * (u * v) ≤ (u + v) ^ 2 := by nlinarith only [sq_nonneg (u - v)]
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul h (le_add_of_nonneg_right hz : s ≤ s + mean u v x y)
      hs.le (sq_nonneg _)) (sq_nonneg (√x - √y))
  linarith only [h']

/-- The two-pole identity is also a concavity certificate for the Mathlib Jensen API. -/
theorem strictConcave_kernel (hs : 0 < s) : StrictConcaveOn ℝ (Set.Ici 0) (kernel s) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy hxy u v hu hv hw
  have hsum : 0 < u + v := add_pos hu hv
  have h : 0 < excess s u v x y :=
    lt_of_le_of_ne (excess_nonneg hs hu.le hv.le hsum hx hy) (Ne.symm (fun e => by
      rcases (excess_eq_zero_iff hs hu.le hv.le hsum hx hy).mp e with e | e | e
      · exact hu.ne' e
      · exact hv.ne' e
      · exact hxy e))
  simp only [excess, mean, hw, one_mul, div_one] at h
  simp only [smul_eq_mul]
  linarith only [h]

variable {ι : Type*} {I : Finset ι} {w m : ι → ℝ}

/-- The exact correction beyond Jensen for one whole block of squared masses.
The cancelling linear term uses the unnormalised first moment. -/
theorem block_identity (hs : 0 < s) (hw : ∀ i ∈ I, 0 ≤ w i) (hW : 0 < ∑ i ∈ I, w i)
    (hm : ∀ i ∈ I, 0 ≤ m i) :
    let z := I.centerMass w m
    (∑ i ∈ I, w i * (kernel s z - kernel s (m i))) =
      s / (s + z) ^ 2 * ∑ i ∈ I, w i * (m i - z) ^ 2 / (s + m i) := by
  intro z
  have hz : 0 ≤ z :=
    (convex_Ici (𝕜 := ℝ) (0 : ℝ)).centerMass_mem (z := m) hw hW hm
  have hmoment : ∑ i ∈ I, w i * (z - m i) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    dsimp only [z, centerMass, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hW.ne', one_mul, sub_self]
  calc
    _ = ∑ i ∈ I, s / (s + z) ^ 2 *
        (w i * (z - m i) + w i * (m i - z) ^ 2 / (s + m i)) := by
          refine sum_congr rfl fun i hi => ?_
          have hmi := hm i hi
          unfold kernel
          field_simp
          ring
    _ = _ := by rw [← mul_sum, sum_add_distrib, hmoment, zero_add]

/-- The equality case on the support of a normalized spectral block. -/
theorem block_exact_iff (hs : 0 < s) (hw : ∀ i ∈ I, 0 ≤ w i) (hW : ∑ i ∈ I, w i = 1)
    (hm : ∀ i ∈ I, 0 ≤ m i) :
    kernel s (∑ i ∈ I, w i * m i) = (∑ i ∈ I, w i * kernel s (m i)) ↔
      ∀ ⦃j⦄, j ∈ I → w j ≠ 0 → ∀ ⦃k⦄, k ∈ I → w k ≠ 0 → m j = m k := by
  simpa only [smul_eq_mul] using
    (strictConcave_kernel hs).map_sum_eq_iff_of_nonneg (p := m) hw hW hm

/-- Omitting spectra of total residue at most ω decreases the response by at most ω. -/
theorem missing_response {ω : ℝ} (hs : 0 < s) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hm : ∀ i ∈ I, 0 ≤ m i) (hω : ∑ i ∈ I, w i ≤ ω) :
    0 ≤ (∑ i ∈ I, w i * kernel s (m i)) ∧ (∑ i ∈ I, w i * kernel s (m i)) ≤ ω := by
  constructor
  · exact sum_nonneg fun i hi =>
      mul_nonneg (hw i hi) (div_nonneg (hm i hi) (add_nonneg hs.le (hm i hi)))
  · apply le_trans _ hω
    exact sum_le_sum fun i hi => mul_le_of_le_one_right (hw i hi)
      ((div_le_one (add_pos_of_pos_of_nonneg hs (hm i hi))).mpr (le_add_of_nonneg_left hs.le))

/-- The k-th moment of the omitted squared masses, including k = 0. -/
theorem missing_moment {ω M : ℝ} (k : ℕ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hm : ∀ i ∈ I, 0 ≤ m i) (hω : ∑ i ∈ I, w i ≤ ω)
    (hM : 0 ≤ M) (hle : ∀ i ∈ I, m i ≤ M) :
    0 ≤ (∑ i ∈ I, w i * m i ^ k) ∧ (∑ i ∈ I, w i * m i ^ k) ≤ ω * M ^ k := by
  constructor
  · exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hm i hi) _)
  · calc
      _ ≤ ∑ i ∈ I, w i * M ^ k := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm i hi) (hle i hi) k) (hw i hi)
      _ = _ := (sum_mul I w (M ^ k)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hω (pow_nonneg hM _)

/-- The resolved pair is merged, all poles in I are omitted.
The signed uncertainty is asymmetric because the two operations have opposite signs. -/
theorem incomplete_pair {ω : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 < u + v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : ∀ i ∈ I, 0 ≤ w i) (hm : ∀ i ∈ I, 0 ≤ m i)
    (hω : ∑ i ∈ I, w i ≤ ω) :
    let error := (u + v) * kernel s (mean u v x y) -
      (u * kernel s x + v * kernel s y + ∑ i ∈ I, w i * kernel s (m i))
    (-ω) ≤ error ∧ error ≤ (u + v) * (√x - √y) ^ 2 / (4 * s) := by
  intro error
  have he : error = excess s u v x y - ∑ i ∈ I, w i * kernel s (m i) := by
    unfold error excess
    ring
  rw [he]
  obtain ⟨lo, hi⟩ := missing_response hs hr hm hω
  exact ⟨by linarith only [hi, excess_nonneg hs hu hv hw hx hy],
    by linarith only [lo, excess_le hs hu hv hw hx hy]⟩

/-- The measured loss in the ordinary unnormalised convention of the paper,
with a variance bound that applies to any number of lines. -/
theorem block_excess (hs : 0 < s) (hw : ∀ i ∈ I, 0 ≤ w i) (hW : 0 < ∑ i ∈ I, w i)
    (hm : ∀ i ∈ I, 0 ≤ m i) :
    let z := I.centerMass w m
    let E := (∑ i ∈ I, w i) * kernel s z - ∑ i ∈ I, w i * kernel s (m i)
    E = s / (s + z) ^ 2 * ∑ i ∈ I, w i * (m i - z) ^ 2 / (s + m i) ∧
      0 ≤ E ∧ E ≤ (∑ i ∈ I, w i * (m i - z) ^ 2) / (s + z) ^ 2 := by
  intro z E
  have e : E = s / (s + z) ^ 2 * ∑ i ∈ I, w i * (m i - z) ^ 2 / (s + m i) := by
    rw [← block_identity hs hw hW hm]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rfl
  refine ⟨e, ?_⟩
  have hz : 0 ≤ z :=
    (convex_Ici (𝕜 := ℝ) (0 : ℝ)).centerMass_mem (z := m) hw hW hm
  rw [e]
  constructor
  · exact mul_nonneg (by positivity) (sum_nonneg fun i hi =>
      div_nonneg (mul_nonneg (hw i hi) (sq_nonneg _)) (add_nonneg hs.le (hm i hi)))
  · rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hmi := hm i hi
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg (hw i hi) (sq_nonneg (m i - z))) hmi]

/-- Additive penalty for using an externally chosen centre instead of the true mean. -/
theorem centre_displacement (hs : 0 < s) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ I, w i) (hm : ∀ i ∈ I, 0 ≤ m i) (hx : 0 ≤ x) :
    let z := I.centerMass w m
    let W := ∑ i ∈ I, w i
    W * kernel s x - W * kernel s z = W * s * (x - z) / ((s + x) * (s + z)) := by
  intro z W
  have hz : 0 ≤ z :=
    (convex_Ici (𝕜 := ℝ) (0 : ℝ)).centerMass_mem (z := m) hw hW hm
  unfold kernel
  field_simp
  ring

/-- Finite batches of separately merged pairs with a disjoint, unobserved residual spectrum. -/
theorem incomplete_pairs {κ : Type*} (J : Finset κ) (a b p q : κ → ℝ)
    (hs : 0 < s) (ha : ∀ j ∈ J, 0 ≤ a j) (hb : ∀ j ∈ J, 0 ≤ b j)
    (hsum : ∀ j ∈ J, 0 < a j + b j) (hp : ∀ j ∈ J, 0 ≤ p j) (hq : ∀ j ∈ J, 0 ≤ q j)
    {ω : ℝ} (hr : ∀ i ∈ I, 0 ≤ w i) (hm : ∀ i ∈ I, 0 ≤ m i)
    (hω : ∑ i ∈ I, w i ≤ ω) :
    let merged := ∑ j ∈ J, (a j + b j) * kernel s (mean (a j) (b j) (p j) (q j))
    let full := (∑ j ∈ J, (a j * kernel s (p j) + b j * kernel s (q j))) +
      ∑ i ∈ I, w i * kernel s (m i)
    (-ω) ≤ merged - full ∧ merged - full ≤
      ∑ j ∈ J, (a j + b j) * (√(p j) - √(q j)) ^ 2 / (4 * s) := by
  intro merged full
  have e : merged - full = (∑ j ∈ J, excess s (a j) (b j) (p j) (q j)) -
      ∑ i ∈ I, w i * kernel s (m i) := by
    simp only [merged, full, excess, sum_sub_distrib, sum_add_distrib]
    ring
  have lo : 0 ≤ ∑ j ∈ J, excess s (a j) (b j) (p j) (q j) := sum_nonneg fun j hj =>
    excess_nonneg hs (ha j hj) (hb j hj) (hsum j hj) (hp j hj) (hq j hj)
  have hi := sum_le_sum (s := J) fun j hj =>
    excess_le hs (ha j hj) (hb j hj) (hsum j hj) (hp j hj) (hq j hj)
  obtain ⟨hlo, hhi⟩ := missing_response hs hr hm hω
  rw [e]
  exact ⟨by linarith only [lo, hhi], (sub_le_self _ hlo).trans hi⟩

end GHUX.Grouped
