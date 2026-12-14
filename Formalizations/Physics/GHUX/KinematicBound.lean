/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Kinematic
public import Mathlib.Tactic.NormNum

/-!
# Rational enclosure of the kinematic maximum

The root of H is located with rational arithmetic by argument reduction of logarithms and Taylor
remainders from Mathlib. At the critical point the logarithm is replaced by its rational
expression. The bounds of the maximum are proved for 0≤y<1, without numerical rounding or the
intervention of an external verifier.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Kinematic
noncomputable section
open Real Set

def smallSum (z : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, z ^ (i + 1) / (i + 1 : ℝ)

def tail (z : ℝ) (n : ℕ) := |z| ^ (n + 1) / (1 - |z|)

private theorem small_log {z : ℝ} (hz : |z| < 1) (n : ℕ) :
    -smallSum z n - tail z n ≤ log (1-z) ∧ log (1-z) ≤ -smallSum z n + tail z n := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le hz n)
  unfold smallSum tail
  constructor <;> linarith only [h.1,h.2]

private theorem log2_enclosed :
    0.69314718055994 < log 2 ∧ log 2 < 0.69314718055995 := by
  have h1 := small_log (by norm_num : |(1/10:ℝ)| < 1) 16
  have h2 := small_log (by norm_num : |(1-2*(9/10:ℝ)^7)| < 1) 11
  have he : log (1-(1-2*(9/10:ℝ)^7)) = log 2 + 7*log (1-(1/10:ℝ)) := by
    rw [sub_sub_cancel,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [he] at h2
  norm_num [smallSum,tail,Finset.sum_range_succ] at h1 h2
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

def residual (y : ℝ) := 1 - (1+y)/(64*(1-y))

private theorem artanh_enclosed {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (hz : |residual y| < 1) :
    3*0.69314718055994 + (-smallSum (residual y) 9 - tail (residual y) 9)/2 < artanh y ∧
    artanh y < 3*0.69314718055995 + (-smallSum (residual y) 9 + tail (residual y) 9)/2 := by
  have h1 : 0 < 1+y := by linarith only [hy.1]
  have h2 : 0 < 1-y := sub_pos.mpr hy.2
  have hh : 0 < 1-residual y := by unfold residual; rw [sub_sub_cancel]; positivity
  have he : (1+y)/(1-y) = 2^6*(1-residual y) := by
    unfold residual
    rw [sub_sub_cancel]
    field_simp
    ring
  have hl := small_log hz 9
  rw [Real.artanh_eq_half_log ⟨by linarith only [hy.1],hy.2.le⟩,he,
    Real.log_mul (by norm_num) hh.ne',Real.log_pow]
  norm_num
  constructor <;> linarith only [hl.1,hl.2,log2_enclosed.1,log2_enclosed.2]

def lower : ℝ := 0.9703546923700
def upper : ℝ := 0.9703546923702

set_option maxHeartbeats 900000 in
private theorem h_lower : 0 < H lower := by
  have h := (artanh_enclosed (by norm_num [lower] : lower ∈ Ioo (0:ℝ) 1)
    (by norm_num [residual,lower])).2
  apply sub_pos.mpr
  apply h.trans
  norm_num [lower,G,smallSum,tail,residual,Finset.sum_range_succ]

set_option maxHeartbeats 900000 in
private theorem h_upper : H upper < 0 := by
  have h := (artanh_enclosed (by norm_num [upper] : upper ∈ Ioo (0:ℝ) 1)
    (by norm_num [residual,upper])).1
  apply sub_neg.mpr
  apply lt_trans _ h
  norm_num [upper,G,smallSum,tail,residual,Finset.sum_range_succ]

theorem critical : ∃ c ∈ Ioo lower upper, H c = 0 := by
  have hc : ContinuousOn H (Icc lower upper) := by
    intro x hx
    have hu : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num [lower]) hx.1,
      lt_of_le_of_lt hx.2 (by norm_num [upper])⟩
    exact (der_h hu).continuousAt.continuousWithinAt
  obtain ⟨c,hc',hz⟩ := intermediate_value_Icc' (by norm_num [lower,upper] : lower ≤ upper) hc
    (show (0:ℝ) ∈ Icc (H upper) (H lower) from ⟨h_upper.le,h_lower.le⟩)
  exact ⟨c,⟨hc'.1.lt_of_ne (by rintro rfl; exact h_lower.ne' hz),
    hc'.2.lt_of_ne (by rintro rfl; exact h_upper.ne hz)⟩,hz⟩

def numerator (y : ℝ) := 27*y^8+10*y^6+20*y^4+30*y^2+9

theorem critical_value {c : ℝ} (hc : c ∈ Ioo 0 1) (hz : H c = 0) :
    K c = numerator c / (c*G (c^2)) := by
  have h := hc.1
  have hg := g_pos (Ioo_subset_Icc_self (square_inside hc))
  unfold H at hz
  rw [K,← sub_eq_zero.mp hz]
  field_simp
  unfold G numerator
  ring

theorem maximum :
    ∃ c ∈ Ioo lower upper,
      (∀ y ∈ Ico (0:ℝ) 1, y ≠ c → K y < K c) ∧
      12.25650730 < K c ∧ K c < 12.25650731 := by
  obtain ⟨c,hc,hz⟩ := critical
  have hl : 0 < lower := by norm_num [lower]
  have hu : upper < 1 := by norm_num [upper]
  have h : c ∈ Ioo 0 1 := ⟨hl.trans hc.1,hc.2.trans hu⟩
  refine ⟨c,hc,fun _ hy hn => global_max h hz hy hn,?_⟩
  rw [critical_value h hz]
  have hco := h.1
  have h1 := hc.1.le
  have h2 := hc.2.le
  have h3 := hl.trans_le (h1.trans h2)
  have hg := g_pos (Ioo_subset_Icc_self (square_inside h))
  have hd : 0 < c*G (c^2) := mul_pos hco hg
  have hh : 0 < 3*(lower^2)^3+4*(lower^2)^2-upper^2+2 := by norm_num [lower,upper]
  constructor
  · rw [lt_div_iff₀ hd]
    calc
      _ ≤ 12.25650730 * (upper*(3*(upper^2)^3+4*(upper^2)^2-lower^2+2)) := by
        unfold G
        gcongr
        exact hg.le
      _ < numerator lower := by norm_num [lower,upper,numerator]
      _ ≤ _ := by unfold numerator; gcongr
  · rw [div_lt_iff₀ hd]
    calc
      _ ≤ numerator upper := by unfold numerator; gcongr
      _ < 12.25650731 * (lower*(3*(lower^2)^3+4*(lower^2)^2-upper^2+2)) := by
        norm_num [lower,upper,numerator]
      _ ≤ _ := by unfold G; gcongr

end
end GHUX.Kinematic
