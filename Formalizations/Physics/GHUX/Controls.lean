/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Grouped
public import Formalizations.Physics.GHUX.Windows
public import Mathlib.Tactic.NormNum

/-!
# Exact controls of the grouping and of the arc

Computes the error of merging two lines and shows two couplings that coincide at one transfer and
are distinguished at two. Uses rational test data.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX.Controls

open GHUX.Channel
open MeasureTheory Set

/-- Two distinct poles, both with positive weight. -/
theorem nonzero_merge : Grouped.excess 1 1 1 0 1 = 1 / 6 := by
  norm_num [Grouped.excess, Grouped.mean, Grouped.kernel]

/-- Instance of the paper's one-sterile example. -/
def exampleChannel : GHUX.Channel Unit where
  b := fun _ => 1
  v := fun _ => 1
  b_nonneg := fun _ => zero_le_one
  active := ⟨(), one_ne_zero⟩

private theorem k_one : exampleChannel.k 1 = 1 / 2 := by
  norm_num [k, u, g, exampleChannel, Complex.norm_real, Real.norm_eq_abs]

private theorem u_one : exampleChannel.u 1 = 1 / 2 := by
  norm_num [u, exampleChannel]

/-- Figure of the arc, with the original matrix entries and a coincident complex amplitude. -/
theorem one_transfer :
    exampleChannel.matrixAmp 1 (1 / 2) = exampleChannel.matrixAmp 1 4 ∧
    exampleChannel.matrixResponse 1 (1 / 2) = 3 / 13 ∧
    exampleChannel.matrixResponse 1 4 = 10 / 13 := by
  have ha := exampleChannel.matrix_entries (s := 1) (y := 1 / 2) (by norm_num) (by norm_num)
  have hb := exampleChannel.matrix_entries (s := 1) (y := 4) (by norm_num) (by norm_num)
  have hd : exampleChannel.dual 1 (1 / 2) = 4 := by norm_num [dual, k_one]
  rw [ha.1, ha.2, hb.1, hb.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hd, exampleChannel.amp_dual (by norm_num) (by norm_num)]
  · norm_num [response, den, u_one, k_one]
  · norm_num [response, den, u_one, k_one]

/-- The extra observation at transfer 4 breaks that degeneracy. -/
theorem two_transfers :
    ‖exampleChannel.matrixAmp 4 (1 / 2)‖ ≠ ‖exampleChannel.matrixAmp 4 4‖ := by
  have hgs : exampleChannel.g 1 ≠ 0 := by norm_num [g, exampleChannel]
  have hgt : exampleChannel.g 4 ≠ 0 := by norm_num [g, exampleChannel]
  have h (y : ℝ) (hy : 0 < y) := exampleChannel.recover_matrix
    (s := 1) (t := 4) (by norm_num) (by norm_num) (by norm_num) hgs hgt hy
  have ha := h (y := 1 / 2) (by norm_num)
  have hb := h (y := 4) (by norm_num)
  intro hsame
  rw [one_transfer.1, hsame, hb] at ha
  norm_num at ha

/-- Explicit nonvacuity check for the strict product-measure hypothesis.
The two atoms are the same transfers as in the one-direction example. -/
def exampleWindows : GHUX.Windows exampleChannel (Icc 1 4) :=
  let l : Icc (1 : ℝ) 4 := ⟨1, by norm_num⟩
  let r : Icc (1 : ℝ) 4 := ⟨4, by norm_num⟩
  let μ := Measure.dirac l + Measure.dirac r
  { positive := fun s => zero_lt_one.trans_le s.property.1
    μ := μ
    finite := by unfold μ; infer_instance
    a := fun _ => 1
    b := fun s => s
    meas_a := measurable_const
    meas_b := measurable_subtype_coe
    nonneg_a := fun _ => zero_le_one
    nonneg_b := fun s => zero_le_one.trans s.property.1
    bounded := ⟨4, fun s => ⟨by norm_num, s.property.2⟩⟩
    ordered := fun s t h => by simpa only [one_mul, ge_iff_le, sub_nonneg] using h.le
    strict := by
      have h : 0 < μ.prod μ (({l} : Set _) ×ˢ ({r} : Set _)) := by
        have hn : l ≠ r := fun e => by
          have h := congrArg Subtype.val e
          norm_num [l, r] at h
        rw [Measure.prod_prod]
        simp [μ, hn, hn.symm]
      refine lt_of_lt_of_le h (measure_mono ?_)
      rw [singleton_prod_singleton]
      apply singleton_subset_iff.mpr
      refine ⟨by norm_num [l, r], by norm_num [l, r], ?_⟩
      norm_num [g, exampleChannel, l, r] }

/-- In particular, even a finite atomic measure can meet the full window hypotheses. -/
theorem ordered_example :
    exampleWindows.quotient 0 < exampleWindows.quotient 1 :=
  exampleWindows.strictMono_quotient ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

end GHUX.Controls
