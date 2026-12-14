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
# GHU X: scalar bounds and construction for the two-current triangle

For weights w in [0,1]^3 with sum of squares above 2, the sum of squares z and the sum t satisfy z
<= 2+(t-2)^2, z <= t and 2+sqrt(z-2) <= t. Conversely, for 0 < delta <= 1 and proportions p with p_l
<= 1/(3-delta), the real symmetric matrix T = I - delta v v^T has trace 3-delta, diagonal
proportions p, trace of T^2 equal to 2+(1-delta)^2 and 0 <= T <= I. The exact description of the set
of proportions, the convex hull and the weight recovery are not formalized.

## Main results

* `ghux_triW_ineq`: three scalar inequalities for weights in [0,1]^3
* `ghux_triW_construct`: construction of T with prescribed proportions, trace of T^2 and 0<=T<=I

## References

* C. Marín, *Neutrino Masses and Majorana Phases in a Five-Site Inverse Seesaw*, Zenodo (2026), doi:10.5281/zenodo.25189922, `pr:triW`.
-/

@[expose] public section

open Matrix

lemma ghux_aux_sum_three (f : Fin 3 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem ghux_triW_ineq (w : Fin 3 → ℝ) (h0 : ∀ j, 0 ≤ w j) (h1 : ∀ j, w j ≤ 1)
    (hz : 2 < ∑ j, w j ^ 2) :
    ∑ j, w j ^ 2 ≤ 2 + (∑ j, w j - 2) ^ 2 ∧
    ∑ j, w j ^ 2 ≤ ∑ j, w j ∧
    2 + Real.sqrt (∑ j, w j ^ 2 - 2) ≤ ∑ j, w j := by
  have hsq (j : Fin 3) : w j ^ 2 ≤ w j := by
    nlinarith only [mul_nonneg (h0 j) (sub_nonneg.mpr (h1 j))]
  have hzt : ∑ j, w j ^ 2 ≤ ∑ j, w j :=
    Finset.sum_le_sum (fun j _ => hsq j)
  have hquad : ∑ j, w j ^ 2 ≤ 2 + (∑ j, w j - 2) ^ 2 := by
    simp only [ghux_aux_sum_three]
    nlinarith only
      [mul_nonneg (sub_nonneg.mpr (h1 0)) (sub_nonneg.mpr (h1 1)),
       mul_nonneg (sub_nonneg.mpr (h1 0)) (sub_nonneg.mpr (h1 2)),
       mul_nonneg (sub_nonneg.mpr (h1 1)) (sub_nonneg.mpr (h1 2))]
  refine ⟨hquad, hzt, ?_⟩
  have ht : 0 ≤ (∑ j, w j) - 2 := by linarith
  have hroot : Real.sqrt ((∑ j, w j ^ 2) - 2) ≤ (∑ j, w j) - 2 :=
    (Real.sqrt_le_left ht).mpr (by linarith)
  linarith

theorem ghux_triW_construct (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (p : Fin 3 → ℝ)
    (hp0 : ∀ l, 0 ≤ p l) (hp1 : ∑ l, p l = 1) (hpm : ∀ l, p l ≤ 1 / (3 - δ)) :
    ∃ (v : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ),
      ∑ l, v l ^ 2 = 1 ∧ T = 1 - δ • Matrix.vecMulVec v v ∧
      T.trace = 3 - δ ∧ (∀ l, T l l / T.trace = p l) ∧
      (T * T).trace = 2 + (1 - δ) ^ 2 ∧
      (∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (T *ᵥ x) ∧ x ⬝ᵥ (T *ᵥ x) ≤ x ⬝ᵥ x) := by
  have _hp0 := hp0
  classical
  have hδne : δ ≠ 0 := ne_of_gt hδ0
  have ht : 0 < 3 - δ := by linarith
  have htne : 3 - δ ≠ 0 := ne_of_gt ht
  have hn (l : Fin 3) : 0 ≤ 1 - (3 - δ) * p l := by
    have hmul := (le_div_iff₀ ht).mp (hpm l)
    nlinarith only [hmul]
  let v : Fin 3 → ℝ := fun l => Real.sqrt ((1 - (3 - δ) * p l) / δ)
  have hv (l : Fin 3) : v l ^ 2 = (1 - (3 - δ) * p l) / δ := by
    exact Real.sq_sqrt (div_nonneg (hn l) hδ0.le)
  have hp : p 0 + p 1 + p 2 = 1 := by
    simpa only [ghux_aux_sum_three] using hp1
  have hvsum : ∑ l, v l ^ 2 = 1 := by
    rw [ghux_aux_sum_three, hv 0, hv 1, hv 2]
    calc
      (1 - (3 - δ) * p 0) / δ + (1 - (3 - δ) * p 1) / δ +
          (1 - (3 - δ) * p 2) / δ =
          (3 - (3 - δ) * (p 0 + p 1 + p 2)) / δ := by ring
      _ = 1 := by rw [hp]; field_simp [hδne]; ring
  have hvdot : v ⬝ᵥ v = 1 := by
    simpa only [dotProduct, pow_two] using hvsum
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec v v
  let T : Matrix (Fin 3) (Fin 3) ℝ := 1 - δ • P
  have hP2 : P * P = P := by
    dsimp only [P]
    rw [Matrix.vecMulVec_mul_vecMulVec, hvdot, one_smul]
  have hPtr : P.trace = 1 := by
    simpa only [P, Matrix.trace_vecMulVec] using hvdot
  have htr : T.trace = 3 - δ := by
    dsimp only [T]
    rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, hPtr]
    norm_num [smul_eq_mul]
  have hdiag (l : Fin 3) : T l l = (3 - δ) * p l := by
    simp only [T, P, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [← pow_two, hv l]
    field_simp [hδne]; ring
  have hT2 : T * T = 1 + (δ ^ 2 - 2 * δ) • P := by
    dsimp only [T]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hP2]
    apply Matrix.ext
    intro i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have htr2 : (T * T).trace = 2 + (1 - δ) ^ 2 := by
    rw [hT2, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, hPtr]
    norm_num [smul_eq_mul]; ring
  have hTx (x : Fin 3 → ℝ) :
      x ⬝ᵥ (T *ᵥ x) = x ⬝ᵥ x - δ * (v ⬝ᵥ x) ^ 2 := by
    simp [T, P, Matrix.mulVec, dotProduct, Matrix.vecMulVec,
      Matrix.one_apply, Matrix.sub_apply, smul_eq_mul,
      Fin.sum_univ_succ]; ring
  refine ⟨v, T, hvsum, rfl, htr, ?_, htr2, ?_⟩
  · intro l
    rw [hdiag, htr]
    field_simp [htne]
  · intro x
    have hcs : (v ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x := by
      calc
        (v ⬝ᵥ x) ^ 2 ≤ (∑ l, v l ^ 2) * (∑ l, x l ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x
        _ = x ⬝ᵥ x := by rw [hvsum]; simp [dotProduct, pow_two]
    have hdle : δ * (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ x) ^ 2 := by
      nlinarith only
        [mul_nonneg (sub_nonneg.mpr hδ1) (sq_nonneg (v ⬝ᵥ x))]
    have hd0 : 0 ≤ δ * (v ⬝ᵥ x) ^ 2 :=
      mul_nonneg hδ0.le (sq_nonneg _)
    rw [hTx]
    constructor <;> linarith
