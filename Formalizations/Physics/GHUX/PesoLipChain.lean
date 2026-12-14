/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Newton with bounds: from the sums `s_k` to the coefficients `e_k` (GHU X, T8)

Pure real arithmetic. With `k e_k + Σ_{j=1}^{k} s_j e_{k-j} = 0` (`e_0 = 1`, `k = 1..4`) and all
quantities bounded by `B`, the difference of coefficients between two solutions is bounded by
a constant times the sum of the differences of the `s_j`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

theorem abs_mul_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Difference of a product. -/
theorem abs_prod_diff {x x' y y' u w B : ℝ} (hx : |x - x'| ≤ u) (hy : |y - y'| ≤ w)
    (hyB : |y| ≤ B) (hx'B : |x'| ≤ B) : |x * y - x' * y'| ≤ u * B + B * w := by
  have h : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_mul_le' hx hyB
  have h2 := abs_mul_le' hx'B hy
  linarith

/-- Bounds on the `s_j` from those of the `e_i` and from the Newton relations. -/
theorem s_bound (B0 : ℝ) (hB0 : 1 ≤ B0) :
    ∃ B : ℝ, B0 ≤ B ∧ ∀ e1 e2 e3 e4 s1 s2 s3 s4 : ℝ,
      e1 + s1 = 0 → 2 * e2 + s1 * e1 + s2 = 0 → 3 * e3 + s1 * e2 + s2 * e1 + s3 = 0 →
      4 * e4 + s1 * e3 + s2 * e2 + s3 * e1 + s4 = 0 →
      |e1| ≤ B0 → |e2| ≤ B0 → |e3| ≤ B0 → |e4| ≤ B0 →
      |s1| ≤ B ∧ |s2| ≤ B ∧ |s3| ≤ B ∧ |s4| ≤ B := by
  have hB00 : 0 ≤ B0 := by linarith
  obtain ⟨b1, hb1⟩ : ∃ b : ℝ, b = B0 := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b : ℝ, b = 2 * B0 + B0 * b1 := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ b : ℝ, b = 3 * B0 + B0 * (b1 + b2) := ⟨_, rfl⟩
  obtain ⟨b4, hb4⟩ : ∃ b : ℝ, b = 4 * B0 + B0 * (b1 + b2 + b3) := ⟨_, rfl⟩
  have p1 : 0 ≤ b1 := by rw [hb1]; exact hB00
  have p2 : 0 ≤ b2 := by rw [hb2]; positivity
  have p3 : 0 ≤ b3 := by rw [hb3]; positivity
  have p4 : 0 ≤ b4 := by rw [hb4]; positivity
  refine ⟨b1 + b2 + b3 + b4, by linarith, ?_⟩
  intro e1 e2 e3 e4 s1 s2 s3 s4 r1 r2 r3 r4 a1 a2 a3 a4
  have hs1 : |s1| ≤ b1 := by
    have : s1 = -e1 := by linarith
    rw [this, abs_neg, hb1]; exact a1
  have hs2 : |s2| ≤ b2 := by
    have m1 := abs_le.mp (abs_mul_le' hs1 a1)
    have e2' := abs_le.mp a2
    rw [abs_le]; constructor <;> nlinarith
  have hs3 : |s3| ≤ b3 := by
    have m1 := abs_le.mp (abs_mul_le' hs1 a2)
    have m2 := abs_le.mp (abs_mul_le' hs2 a1)
    have e3' := abs_le.mp a3
    rw [abs_le]; constructor <;> nlinarith
  have hs4 : |s4| ≤ b4 := by
    have m1 := abs_le.mp (abs_mul_le' hs1 a3)
    have m2 := abs_le.mp (abs_mul_le' hs2 a2)
    have m3 := abs_le.mp (abs_mul_le' hs3 a1)
    have e4' := abs_le.mp a4
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨hs1.trans ?_, hs2.trans ?_, hs3.trans ?_, hs4.trans ?_⟩ <;> linarith

/-- Lipschitz constant of the coefficients with respect to the power sums. -/
def lipC (B : ℝ) : ℝ := 2 * B ^ 3 + 6 * B ^ 2 + 6 * B + 1

/-- Lipschitz bound of the coefficients with respect to the power sums. -/
theorem lip_chain (B : ℝ) (hB : 1 ≤ B)
    (e1 e2 e3 e4 s1 s2 s3 s4 f1 f2 f3 f4 t1 t2 t3 t4 : ℝ)
    (r2 : 2 * e2 + s1 * e1 + s2 = 0)
    (r3 : 3 * e3 + s1 * e2 + s2 * e1 + s3 = 0)
    (r4 : 4 * e4 + s1 * e3 + s2 * e2 + s3 * e1 + s4 = 0)
    (r1 : e1 + s1 = 0) (q1 : f1 + t1 = 0) (q2 : 2 * f2 + t1 * f1 + t2 = 0)
    (q3 : 3 * f3 + t1 * f2 + t2 * f1 + t3 = 0)
    (q4 : 4 * f4 + t1 * f3 + t2 * f2 + t3 * f1 + t4 = 0)
    (be1 : |e1| ≤ B) (be2 : |e2| ≤ B) (be3 : |e3| ≤ B)
    (bt1 : |t1| ≤ B) (bt2 : |t2| ≤ B) (bt3 : |t3| ≤ B) :
    |e1 - f1| ≤ lipC B * (|s1 - t1| + |s2 - t2| + |s3 - t3| + |s4 - t4|) ∧
      |e2 - f2| ≤ lipC B * (|s1 - t1| + |s2 - t2| + |s3 - t3| + |s4 - t4|) ∧
      |e3 - f3| ≤ lipC B * (|s1 - t1| + |s2 - t2| + |s3 - t3| + |s4 - t4|) ∧
      |e4 - f4| ≤ lipC B * (|s1 - t1| + |s2 - t2| + |s3 - t3| + |s4 - t4|) := by
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |s1 - t1| + |s2 - t2| + |s3 - t3| + |s4 - t4| := ⟨_, rfl⟩
  rw [← hD]
  have hD1 := abs_nonneg (s1 - t1)
  have hD2 := abs_nonneg (s2 - t2)
  have hD3 := abs_nonneg (s3 - t3)
  have hD4 := abs_nonneg (s4 - t4)
  have hDn : 0 ≤ D := by rw [hD]; positivity
  have d1 : |s1 - t1| ≤ D := by rw [hD]; linarith
  have d2 : |s2 - t2| ≤ D := by rw [hD]; linarith
  have d3 : |s3 - t3| ≤ D := by rw [hD]; linarith
  have d4 : |s4 - t4| ≤ D := by rw [hD]; linarith
  have a1 : |e1 - f1| ≤ 1 * D := by
    have : e1 - f1 = -(s1 - t1) := by linarith
    rw [this, abs_neg]; linarith
  -- step 2
  have a2 : |e2 - f2| ≤ (2 * B + 1) * D := by
    have x1 := abs_le.mp (abs_prod_diff d1 a1 be1 bt1)
    have x2 := abs_le.mp d2
    have hn := abs_nonneg (e2 - f2)
    have h' : |2 * (e2 - f2)| ≤ (D * B + B * (1 * D)) + D := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h'
    have hX : (D * B + B * (1 * D)) + D = (2 * B + 1) * D := by ring
    linarith
  -- step 3
  have a3 : |e3 - f3| ≤ (2 * B ^ 2 + 4 * B + 1) * D := by
    have x1 := abs_le.mp (abs_prod_diff d1 a2 be2 bt1)
    have x2 := abs_le.mp (abs_prod_diff d2 a1 be1 bt2)
    have x3 := abs_le.mp d3
    have hn := abs_nonneg (e3 - f3)
    have h' : |3 * (e3 - f3)| ≤ ((D * B + B * ((2 * B + 1) * D)) + (D * B + B * (1 * D))) + D := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)] at h'
    have hX : ((D * B + B * ((2 * B + 1) * D)) + (D * B + B * (1 * D))) + D
        = (2 * B ^ 2 + 4 * B + 1) * D := by ring
    linarith
  -- step 4
  have a4 : |e4 - f4| ≤ lipC B * D := by
    have x1 := abs_le.mp (abs_prod_diff d1 a3 be3 bt1)
    have x2 := abs_le.mp (abs_prod_diff d2 a2 be2 bt2)
    have x3 := abs_le.mp (abs_prod_diff d3 a1 be1 bt3)
    have x4 := abs_le.mp d4
    have hn := abs_nonneg (e4 - f4)
    have h' : |4 * (e4 - f4)| ≤ (((D * B + B * ((2 * B ^ 2 + 4 * B + 1) * D))
        + (D * B + B * ((2 * B + 1) * D))) + (D * B + B * (1 * D))) + D := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at h'
    have hX : (((D * B + B * ((2 * B ^ 2 + 4 * B + 1) * D))
        + (D * B + B * ((2 * B + 1) * D))) + (D * B + B * (1 * D))) + D = lipC B * D := by
      unfold lipC; ring
    linarith
  have hC1 : (1:ℝ) ≤ lipC B := by unfold lipC; nlinarith [mul_nonneg hB0 hB0, mul_nonneg (mul_nonneg hB0 hB0) hB0]
  have hC2 : 2 * B + 1 ≤ lipC B := by unfold lipC; nlinarith [mul_nonneg hB0 hB0, mul_nonneg (mul_nonneg hB0 hB0) hB0]
  have hC3 : 2 * B ^ 2 + 4 * B + 1 ≤ lipC B := by
    unfold lipC; nlinarith [mul_nonneg hB0 hB0, mul_nonneg (mul_nonneg hB0 hB0) hB0]
  refine ⟨a1.trans (mul_le_mul_of_nonneg_right hC1 hDn),
    a2.trans (mul_le_mul_of_nonneg_right hC2 hDn),
    a3.trans (mul_le_mul_of_nonneg_right hC3 hDn), a4⟩

end GHUX.Spectral.Peso
