module
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Evaluation of the series for the length-six density calculation


## Results and constructions

* `DucciSixDensity.A2_eq`
* `DucciSixDensity.sum_A2`
* `DucciSixDensity.sum_A3`
* `DucciSixDensity.series`
-/

@[expose] public section
noncomputable section
namespace DucciSixDensity

/-- Here a = r + 3, with the original summation index j + 2. -/
def A2 (r : ℕ) : ℝ :=
  (2 + ∑ j ∈ Finset.range (r + 1), (2 : ℝ) ^ (j + 1) * 2 ^ (j + 2)) / 4 ^ (r + 2)

theorem A2_eq (r : ℕ) : A2 r = 2 / 3 * (1 - (1 / 4) ^ (r + 2)) := by
  have num : 2 + (∑ j ∈ Finset.range (r + 1), (2 : ℝ) ^ (j + 1) * 2 ^ (j + 2)) =
      2 / 3 * (4 ^ (r + 2) - 1) := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have h4 : (4 : ℝ) ^ r = (2 ^ r) ^ 2 := by
        rw [pow_right_comm, show (2 : ℝ) ^ 2 = 4 by norm_num]
      simp only [pow_add, h4]
      ring
  rw [A2, num, div_pow, one_pow]
  field_simp

theorem sum_A2 : HasSum (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 3) * A2 r) (9 / 56) := by
  have h := hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)
  have k := hasSum_geometric_of_lt_one (r := 1 / 8) (by norm_num) (by norm_num)
  convert (h.mul_left (1 / 12)).sub (k.mul_left (1 / 192)) using 1
  · funext r
    rw [A2_eq, pow_add, pow_add, show (1 / 8 : ℝ) = 1 / 2 * (1 / 4) by norm_num, mul_pow]
    ring
  · norm_num

/-- Here b = r + 1. -/
theorem sum_A3 : HasSum (fun r : ℕ =>
    (2 / 3 ^ (r + 1) : ℝ) * (1 / 3) ^ (2 * (r + 1))) (1 / 13) := by
  have h := hasSum_geometric_of_lt_one (r := 1 / 27) (by norm_num) (by norm_num)
  convert h.mul_left (2 / 27) using 1
  · funext r
    rw [show (1 / 27 : ℝ) = (1 / 3) ^ 3 by norm_num, pow_mul (1 / 3 : ℝ) 2,
      pow_succ, pow_succ, pow_right_comm (1 / 3 : ℝ) 2, pow_right_comm (1 / 3 : ℝ) 3, div_pow]
    ring
  · norm_num

theorem series :
    (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 3) * A2 r) = 9 / 56 ∧
    (∑' r : ℕ, (2 / 3 ^ (r + 1) : ℝ) * (1 / 3) ^ (2 * (r + 1))) = 1 / 13 :=
  ⟨sum_A2.tsum_eq, sum_A3.tsum_eq⟩

end DucciSixDensity
