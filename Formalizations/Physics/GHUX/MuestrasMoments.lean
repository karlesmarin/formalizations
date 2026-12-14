/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.MuestrasModel
public import Formalizations.Physics.GHUX.SieteStatement

/-!
# Moment identity of T12: `∂ₓ^k G(0)/k! = (-1)^k M_{k+1}` (GHU X)

For `A = 𝓜²` (`G(x) = K(1/x)/x = Σ_{j≥1} (-x)^{j-1} M_j`):
`iteratedDeriv k (Gfun p) 0 = (-1)^k k! M_{k+1}` with `M_k = ((A^k)_{νν}).re` (it is
`Parameters.activeMoment` of T9). It connects the premise `inverse` of `Bridge` (inverse bound of
derivatives at 0) with `eq:soloactiva` of `th:activa` (bound on `M_1..M_8`).

Proof: `A R = Σ_{k<N} (-x)^k A^{k+1} + (-x)^N A^{N+1} R` with `R = (1 + xA)⁻¹` (from
`R = 1 - xAR`), and `x^N H` does not contribute to the derivatives of order `< N` at `0` (Leibniz
formula).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open Matrix Finset GHUX.Spectral
open scoped ContDiff

noncomputable section

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem shift_inv (A : Matrix n n ℂ) {x : ℝ} (hx : IsUnit ((1 : Matrix n n ℂ) + (x : ℂ) • A)) (m : ℕ) :
    A ^ m * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹ =
      A ^ m - (x : ℂ) • (A ^ (m + 1) * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹) := by
  have h : ((1 : Matrix n n ℂ) + (x : ℂ) • A) * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hx)
  have e : A ^ m * (((1 : Matrix n n ℂ) + (x : ℂ) • A) * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹) =
      A ^ m := by rw [h, Matrix.mul_one]
  have e' : A ^ m * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹ +
      (x : ℂ) • (A ^ (m + 1) * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹) = A ^ m := by
    simpa [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, pow_succ,
      Matrix.mul_assoc] using e
  exact eq_sub_of_add_eq e'

theorem neumann (A : Matrix n n ℂ) {x : ℝ} (hx : IsUnit ((1 : Matrix n n ℂ) + (x : ℂ) • A))
    (N : ℕ) :
    A * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹ =
      ∑ k ∈ range N, (-(x : ℂ)) ^ k • A ^ (k + 1) +
        (-(x : ℂ)) ^ N • (A ^ (N + 1) * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, sum_range_succ, shift_inv A hx (N + 1), pow_succ (-(x : ℂ)) N]
    module

theorem entry_neumann (A : Matrix n n ℂ) (i j : n) {x : ℝ}
    (hx : IsUnit ((1 : Matrix n n ℂ) + (x : ℂ) • A)) (N : ℕ) :
    ((A * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹) i j).re =
      ∑ k ∈ range N, (-x) ^ k * ((A ^ (k + 1)) i j).re +
        (-x) ^ N * ((A ^ (N + 1) * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹) i j).re := by
  have := congrArg (fun M : Matrix n n ℂ => (M i j).re) (neumann A hx N)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Complex.add_re,
    Complex.re_sum, ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at this
  exact this

theorem eventually_unit (A : Matrix n n ℂ) :
    ∀ᶠ x : ℝ in nhds 0, IsUnit ((1 : Matrix n n ℂ) + (x : ℂ) • A) := by
  have hc : Continuous fun x : ℝ => ((1 : Matrix n n ℂ) + (x : ℂ) • A).det := by
    have : Continuous fun x : ℝ => (1 : Matrix n n ℂ) + (x : ℂ) • A :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    exact this.matrix_det
  have h0 : ((1 : Matrix n n ℂ) + ((0 : ℝ) : ℂ) • A).det ≠ 0 := by simp
  filter_upwards [hc.continuousAt.eventually_ne h0] with x hx
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)

/-- `∂ₓ^k` at `0` of the entry `(A (1 + xA)⁻¹)_{ij}.re` is `(-1)^k k! (A^{k+1})_{ij}.re`. -/
theorem iteratedDeriv_entry_zero (A : Matrix n n ℂ) (i j : n) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => ((A * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹) i j).re) 0 =
      (-1) ^ k * (k.factorial : ℝ) * ((A ^ (k + 1)) i j).re := by
  let H : ℝ → ℝ := fun x => ((A ^ (k + 1 + 1) * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹) i j).re
  have hH : ContDiffAt ℝ k H 0 := by
    have h1 : IsUnit ((1 : Matrix n n ℂ) + ((0 : ℝ) : ℂ) • A) := by simp
    refine (scalar_contDiffAt A (A ^ (k + 1 + 1)) i j h1).of_le ?_
    exact_mod_cast (le_top : ((k : ℕ∞)) ≤ ⊤)
  have hev : (fun x : ℝ => ((A * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹) i j).re) =ᶠ[nhds 0]
      fun x : ℝ => (∑ m ∈ range (k + 1), ((-1) ^ m * ((A ^ (m + 1)) i j).re) * x ^ m) +
        x ^ (k + 1) * (((-1) ^ (k + 1)) * H x) := by
    filter_upwards [eventually_unit A] with x hx
    rw [entry_neumann A i j hx (k + 1)]
    congr 1
    · apply Finset.sum_congr rfl
      intro m _
      rw [neg_pow]; ring
    · rw [neg_pow]; ring
  rw [Filter.EventuallyEq.iteratedDeriv_eq k hev]
  have hs : ∀ m ∈ range (k + 1), ContDiffAt ℝ k
      (fun x : ℝ => ((-1) ^ m * ((A ^ (m + 1)) i j).re) * x ^ m) 0 :=
    fun m _ => (contDiff_const.mul (contDiff_id.pow m)).contDiffAt
  have hsum : ContDiffAt ℝ k (fun x : ℝ =>
      ∑ m ∈ range (k + 1), ((-1) ^ m * ((A ^ (m + 1)) i j).re) * x ^ m) 0 :=
    (ContDiff.sum fun m _ => contDiff_const.mul (contDiff_id.pow m)).contDiffAt
  have hp : ContDiffAt ℝ k (fun x : ℝ => x ^ (k + 1)) 0 :=
    (contDiff_id.pow (k + 1)).contDiffAt
  have hprod : ContDiffAt ℝ k (fun x : ℝ => x ^ (k + 1) * (((-1) ^ (k + 1)) * H x)) 0 :=
    hp.mul (contDiffAt_const.mul hH)
  have hA : iteratedDeriv k (fun x : ℝ =>
      ∑ m ∈ range (k + 1), ((-1) ^ m * ((A ^ (m + 1)) i j).re) * x ^ m) 0 =
      (-1) ^ k * (k.factorial : ℝ) * ((A ^ (k + 1)) i j).re := by
    rw [iteratedDeriv_fun_sum hs]
    have hterm : ∀ m ∈ range (k + 1),
        iteratedDeriv k (fun x : ℝ => ((-1) ^ m * ((A ^ (m + 1)) i j).re) * x ^ m) 0 =
          if k = m then ((-1) ^ m * ((A ^ (m + 1)) i j).re) * (k.factorial : ℝ) else 0 := by
      intro m _
      rw [iteratedDeriv_const_mul_field _ (fun x : ℝ => x ^ m), iteratedDeriv_fun_pow_zero]
      by_cases h : k = m
      · subst h; simp
      · simp [h]
    have hk : k ∈ range (k + 1) := mem_range.mpr (Nat.lt_succ_self k)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (range (k + 1)) k]
    simp only [hk, ↓reduceIte]
    ring
  have hB : iteratedDeriv k (fun x : ℝ => x ^ (k + 1) * (((-1) ^ (k + 1)) * H x)) 0 = 0 := by
    rw [iteratedDeriv_fun_mul hp (contDiffAt_const.mul hH)]
    apply Finset.sum_eq_zero
    intro m hm
    have hne : m ≠ k + 1 := by have := mem_range.mp hm; omega
    rw [iteratedDeriv_fun_pow_zero]
    simp [hne]
  rw [iteratedDeriv_fun_add hsum hprod, hA, hB, add_zero]

end General

/-- Active moment `M_k = ((𝓜²)^k)_{νν}.re` (equal to `Parameters.activeMoment` of T9). -/
def moment (p : Parameters) (k : ℕ) : ℝ := ((((p.physical ^ 2) ^ k) (Sum.inl 0) (Sum.inl 0))).re

/-- `∂ₓ^k Gfun(0) = (-1)^k k! M_{k+1}`: `G(x) = Σ_j (-x)^{j-1} M_j`. -/
theorem iteratedDeriv_Gfun_zero (p : Parameters) (k : ℕ) :
    iteratedDeriv k (Gfun p) 0 = (-1) ^ k * (k.factorial : ℝ) * moment p (k + 1) :=
  iteratedDeriv_entry_zero (p.physical ^ 2) (Sum.inl 0) (Sum.inl 0) k

/-- `moment` is the `Parameters.activeMoment` of T9 (`siete`), the one used by `th:activa` (T10). -/
theorem moment_eq_activeMoment (p : Parameters) (k : ℕ) : moment p k = p.activeMoment k := rfl

end

end GHUX.Muestras
