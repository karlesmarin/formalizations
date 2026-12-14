/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Interval.Set.Basic

/-!
# Reading windows and designs (GHU X, T12, `th:muestras`)

A *window* is a probability `μ` concentrated (almost surely) on a compact interval `[lo, hi]` of
squared transfers `s` («One reading is an average of `K` against a known probability on a compact
interval of `s`. Points are allowed and intervals must be disjoint»). A Dirac mass is the window
with `lo = hi`. A *design* of `n` readings in `(S₀,∞)` is `n` windows with lower endpoints `> S₀`
that are disjoint (ordered by increasing index, which is a choice of numbering and loses no
generality). The dilation `s ↦ L s` moves the window and the measure at once.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open MeasureTheory Set

/-- Window: a probability concentrated on `[lo, hi]`. -/
structure Window where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi
  supp : ∀ᵐ s ∂μ, s ∈ Icc lo hi

instance instIsProbabilityMeasureWindowMu (w : Window) : IsProbabilityMeasure w.μ := w.prob

/-- Design of `n` readings in `(S₀,∞)`: disjoint windows (the upper endpoint of each one strictly
below the lower endpoint of the next). -/
structure Design (n : ℕ) (S₀ : ℝ) where
  win : Fin n → Window
  above : ∀ i, S₀ < (win i).lo
  disjoint : ∀ i j, i < j → (win i).hi < (win j).lo

namespace Window

/-- Reading of a response `K` by the window `w`: the average `∫ K dμ`. -/
noncomputable def read (w : Window) (K : ℝ → ℝ) : ℝ := ∫ s, K s ∂w.μ

/-- Joint dilation of the window and its measure by `s ↦ L s` (`L > 0`). -/
noncomputable def dilate (L : ℝ) (hL : 0 < L) (w : Window) : Window where
  μ := w.μ.map (fun s => L * s)
  prob := by
    have := w.prob
    infer_instance
  lo := L * w.lo
  hi := L * w.hi
  le := mul_le_mul_of_nonneg_left w.le hL.le
  supp := by
    have hm : Measurable (fun s : ℝ => L * s) := measurable_const_mul L
    refine (ae_map_iff hm.aemeasurable
      (p := fun s => s ∈ Icc (L * w.lo) (L * w.hi)) measurableSet_Icc).2 ?_
    filter_upwards [w.supp] with s hs
    exact ⟨mul_le_mul_of_nonneg_left hs.1 hL.le, mul_le_mul_of_nonneg_left hs.2 hL.le⟩

/-- Reading of the dilated window: `∫ K (L s) dμ(s)`. -/
theorem read_dilate (L : ℝ) (hL : 0 < L) (w : Window) (K : ℝ → ℝ) :
    (w.dilate L hL).read K = ∫ s, K (L * s) ∂w.μ := by
  unfold Window.read Window.dilate
  exact ((Homeomorph.mulLeft₀ L hL.ne').measurableEmbedding.integral_map K)

end Window

end GHUX.Muestras
