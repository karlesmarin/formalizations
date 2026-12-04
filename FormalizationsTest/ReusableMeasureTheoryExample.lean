/-
Usage example of the reusable layer, area MeasureTheory, with the minimal import of that area: the
same code a user pastes into a file of their own project (README, section "Reusable layer").
-/
import Formalizations.Reusable.MeasureTheory

open Formalizations.Reusable MeasureTheory

/-- Torricelli's trumpet has finite volume. -/
example :
    volume {q : (ℝ × ℝ) × ℝ | 1 ≤ q.2 ∧ Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2) ≤ 1 / q.2} ≠ ⊤ := by
  rw [torricelli_trumpet.1]
  exact ENNReal.ofReal_ne_top

/-- Pappus–Guldin with the region `{r ≤ 0}`: the solid it sweeps is the `z`-axis, of volume `0`. -/
example : volume {q : (ℝ × ℝ) × ℝ | Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2) ≤ 0} = 0 := by
  have h := pappus_guldin_volume_revolution {p : ℝ × ℝ | p.1 ≤ 0}
    (measurableSet_le measurable_fst measurable_const)
  have h0 : ∫⁻ p in {p : ℝ × ℝ | p.1 ≤ 0}, ENNReal.ofReal p.1 = 0 := by
    rw [setLIntegral_congr_fun (measurableSet_le measurable_fst measurable_const)
      (fun p hp => ENNReal.ofReal_of_nonpos hp)]
    simp
  rw [h0, mul_zero] at h
  exact h
