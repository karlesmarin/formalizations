/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Displaced polynomial ladders: two ingredients of a small-time argument

Take `f(n) = ∑ c_j A^j B^j` with `A = b†`, `B = b` in normal order, so that a displacement by `R`
replaces `A, B` by `A + R, B + R`. On every vector of a common invariant domain the displaced
generators, averaged over `±R` (over `±R, ±iR`), minus scalars and divided by `R^(2(k-1))`, with `k`
the degree, converge to a quadratic expression in `A` and `B`. No commutation relation is used. The
gates approximated in arbitrarily short time are closed under products, provided evolutions can be
concatenated, and under strong limits. The passage from the convergence of generators to that of the
evolutions is not in this file.

## Main results

* `QSL.NoFloorSteps.coeff_quad`: the second coefficient, with no commutation relation assumed
* `QSL.NoFloorSteps.tendsto_mean_two`: one term, two displacements, after subtracting the scalar part
* `QSL.NoFloorSteps.tendsto_poly_two`: any polynomial of degree `k = m + 1`, two displacements, after subtracting the scalar part: the lower terms disappear
* `QSL.NoFloorSteps.shifted_I`: A displacement by `iR` is a displacement by `R` of the pair `(i A, -i B)`
* `QSL.NoFloorSteps.tendsto_poly_four`: any polynomial of degree `k = m + 1`, four displacements `±R, ±iR`, after subtracting the scalar part: only `k² AB` is left
* `QSL.NoFloorSteps.cubic_ne_zero`: the cubic term of an even power translated by `a` is nonzero for `k ≥ 2` and `a ≠ 0`
* `QSL.NoFloorSteps.Fast.comp`: products of gates approximated in arbitrarily short time are again so, if evolutions can be concatenated
* `QSL.NoFloorSteps.Fast.of_tendsto`: strong limits of gates approximated in arbitrarily short time are again so

## References

* C. Marín, *Certified Speed-Limit Diagnostics for Deployed Superconducting Quantum Processors*,
  Zenodo (2026), doi:10.5281/zenodo.23783382, `r:nofloor`.
-/

@[expose] public section

noncomputable section

open Polynomial Filter Topology

namespace QSL.NoFloorSteps

section Generators

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Evaluation of a polynomial with operator coefficients at a scalar. -/
def ev (r : ℂ) : (Module.End ℂ D)[X] →+* Module.End ℂ D :=
  eval₂RingHom' (RingHom.id _) (algebraMap ℂ (Module.End ℂ D) r)
    (fun a => (Algebra.commutes r a).symm)

lemma ev_X_add_C (r : ℂ) (A : Module.End ℂ D) : ev r (X + C A) = A + algebraMap ℂ _ r := by
  rw [map_add]
  change eval₂ _ _ X + eval₂ _ _ (C A) = _
  rw [eval₂_X, eval₂_C, RingHom.id_apply, add_comm]

/-- `(A + r)^j (B + r)^j`. -/
def shifted (A B : Module.End ℂ D) (j : ℕ) (r : ℂ) : Module.End ℂ D :=
  (A + algebraMap ℂ _ r) ^ j * (B + algebraMap ℂ _ r) ^ j

/-- The same product as a polynomial in `r`. -/
def poly (A B : Module.End ℂ D) (j : ℕ) : (Module.End ℂ D)[X] := (X + C A) ^ j * (X + C B) ^ j

lemma natDegree_XC_le (M : Module.End ℂ D) : (X + C M).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans ?_
  rw [natDegree_C, max_eq_left (Nat.zero_le _)]
  exact natDegree_X_le

lemma natDegree_poly_le (A B : Module.End ℂ D) (j : ℕ) : (poly A B j).natDegree ≤ 2 * j := by
  have h : ∀ M : Module.End ℂ D, ((X + C M) ^ j).natDegree ≤ j := fun M =>
    (natDegree_pow_le_of_le j (natDegree_XC_le M)).trans (mul_one j).le
  exact (natDegree_mul_le_of_le (h A) (h B)).trans (by omega)

lemma shifted_eq (A B : Module.End ℂ D) (j : ℕ) (r : ℂ) (v : D) :
    shifted A B j r v = ∑ i ∈ Finset.range (2 * j + 1), r ^ i • (poly A B j).coeff i v := by
  have h1 : shifted A B j r = ev r (poly A B j) := by
    rw [poly, map_mul, map_pow, map_pow, ev_X_add_C, ev_X_add_C, shifted]
  have h2 : ev r (poly A B j)
      = ∑ i ∈ Finset.range (2 * j + 1), (poly A B j).coeff i * (algebraMap ℂ _ r) ^ i :=
    eval₂_eq_sum_range' (RingHom.id _) (Nat.lt_succ_of_le (natDegree_poly_le A B j)) _
  rw [h1, h2, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_pow, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul]

lemma coeff_pow (M : Module.End ℂ D) (j i : ℕ) :
    ((X + C M) ^ j).coeff i = M ^ (j - i) * (j.choose i : Module.End ℂ D) :=
  coeff_X_add_C_pow M j i

lemma coeff_top (A B : Module.End ℂ D) (j : ℕ) : (poly A B j).coeff (2 * j) = 1 := by
  have h : ∀ M : Module.End ℂ D, ((X + C M) ^ j).natDegree ≤ j := fun M =>
    (natDegree_pow_le_of_le j (natDegree_XC_le M)).trans (mul_one j).le
  rw [poly, two_mul, coeff_mul_add_eq_of_natDegree_le (h A) (h B), coeff_pow, coeff_pow]
  simp

/-- The limit generator, `j² AB + j(j-1)/2 (A² + B²)`. -/
def quad (A B : Module.End ℂ D) (j : ℕ) : Module.End ℂ D :=
  ((j : ℂ) ^ 2) • (A * B) + (j.choose 2 : ℂ) • (A ^ 2 + B ^ 2)

/-- **The second coefficient**, with no commutation relation assumed. -/
theorem coeff_quad (A B : Module.End ℂ D) (m : ℕ) :
    (poly A B (m + 1)).coeff (2 * m) = quad A B (m + 1) := by
  rw [poly, coeff_mul]
  have hz : ∀ (M : Module.End ℂ D) (i : ℕ), m + 1 < i → ((X + C M) ^ (m + 1)).coeff i = 0 := by
    intro M i hi
    rw [coeff_pow, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, mul_zero]
  have hcast : ∀ (c : ℕ) (M : Module.End ℂ D), M * (c : Module.End ℂ D) = (c : ℂ) • M := by
    intro c M
    rw [← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
  have h0 : ∀ M : Module.End ℂ D, ((X + C M) ^ (m + 1)).coeff (m + 1) = 1 := by
    intro M; rw [coeff_pow]; simp
  have h1 : ∀ M : Module.End ℂ D, ((X + C M) ^ (m + 1)).coeff m = ((m + 1 : ℕ) : ℂ) • M := by
    intro M
    rw [coeff_pow, hcast, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one]
  cases m with
  | zero =>
    simp [quad]
  | succ l =>
    have h2 : ∀ M : Module.End ℂ D,
        ((X + C M) ^ (l + 1 + 1)).coeff l = (((l + 2).choose 2 : ℕ) : ℂ) • M ^ 2 := by
      intro M
      rw [coeff_pow, hcast, show l + 1 + 1 - l = 2 by omega,
        show (l + 1 + 1).choose l = (l + 2).choose 2 from Nat.choose_symm_add (a := l) (b := 2)]
    have hsub : ({(l, l + 2), (l + 1, l + 1), (l + 2, l)} : Finset (ℕ × ℕ)) ⊆
        Finset.HasAntidiagonal.antidiagonal (2 * (l + 1)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      rcases hx with rfl | rfl | rfl <;> simp <;> omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only
      rw [h0, h0, h1, h1, h2, h2, quad, smul_mul_smul_comm, mul_one, one_mul]
      push_cast
      module
    · intro x hx hx'
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Prod.ext_iff, not_and] at hx'
      by_cases h : l + 1 + 1 < x.1
      · rw [hz A _ h, zero_mul]
      · rw [hz B _ (by omega), mul_zero]

/-- Mean over `±R` of a vector polynomial of even degree: only the second coefficient survives. -/
lemma tendsto_mean (q : ℕ → D) (m : ℕ) :
    Tendsto (fun R : ℝ => (((R : ℂ) ^ (2 * m))⁻¹) •
      ((1 / 2 : ℂ) • (∑ i ∈ Finset.range (2 * (m + 1) + 1), (R : ℂ) ^ i • q i +
        ∑ i ∈ Finset.range (2 * (m + 1) + 1), (-(R : ℂ)) ^ i • q i)
          - (R : ℂ) ^ (2 * (m + 1)) • q (2 * (m + 1)))) atTop (𝓝 (q (2 * m))) := by
  have hterm : ∀ i ∈ Finset.range (2 * m), Tendsto (fun R : ℝ =>
      ((((R : ℂ) ^ (2 * m))⁻¹ * ((1 / 2) * ((R : ℂ) ^ i + (-(R : ℂ)) ^ i))) • q i)) atTop
        (𝓝 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : Tendsto (fun R : ℝ => ((R : ℂ) ^ (2 * m))⁻¹ * (R : ℂ) ^ i) atTop (𝓝 0) := by
      have h2 : Tendsto (fun R : ℝ => ((R ^ (2 * m - i))⁻¹ : ℝ)) atTop (𝓝 0) :=
        (tendsto_pow_atTop (by omega)).inv_tendsto_atTop
      have h3 := (Complex.continuous_ofReal.tendsto 0).comp h2
      rw [Complex.ofReal_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with R hR
      have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      have e : (R : ℂ) ^ (2 * m) = (R : ℂ) ^ (2 * m - i) * (R : ℂ) ^ i := by
        rw [← pow_add]; congr 1; omega
      simp only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_pow]
      rw [e, mul_inv, inv_mul_cancel_right₀ (pow_ne_zero _ hR')]
    have h4 : Tendsto (fun R : ℝ => (((R : ℂ) ^ (2 * m))⁻¹ * (R : ℂ) ^ i) *
        ((1 / 2) * (1 + (-1) ^ i))) atTop (𝓝 0) := by
      simpa using h1.mul_const ((1 / 2 : ℂ) * (1 + (-1) ^ i))
    have h5 := h4.smul_const (q i)
    rw [zero_smul] at h5
    refine h5.congr fun R => ?_
    rw [neg_pow]
    congr 1
    ring
  have hsum := (tendsto_finsetSum _ hterm).add_const (q (2 * m))
  rw [Finset.sum_const_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hR' : (R : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hR.ne')
  have e1 : (-(R : ℂ)) ^ (2 * m) = (R : ℂ) ^ (2 * m) := Even.neg_pow (even_two_mul m) _
  have e2 : (-(R : ℂ)) ^ (2 * m + 1) = -(R : ℂ) ^ (2 * m + 1) :=
    Odd.neg_pow (odd_two_mul_add_one m) _
  have e3 : (-(R : ℂ)) ^ (2 * m + 2) = (R : ℂ) ^ (2 * m + 2) :=
    Even.neg_pow (by rw [show 2 * m + 2 = 2 * (m + 1) by ring]; exact even_two_mul _) _
  have e4 : ∑ i ∈ Finset.range (2 * m),
      ((((R : ℂ) ^ (2 * m))⁻¹ * ((1 / 2) * ((R : ℂ) ^ i + (-(R : ℂ)) ^ i))) • q i)
      = ((R : ℂ) ^ (2 * m))⁻¹ • ((1 / 2 : ℂ) • (∑ i ∈ Finset.range (2 * m), (R : ℂ) ^ i • q i +
        ∑ i ∈ Finset.range (2 * m), (-(R : ℂ)) ^ i • q i)) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    module
  have e5 : q (2 * m) = ((R : ℂ) ^ (2 * m))⁻¹ • ((R : ℂ) ^ (2 * m) • q (2 * m)) := by
    rw [smul_smul, inv_mul_cancel₀ hR', one_smul]
  rw [e4]
  conv_lhs => rw [e5]
  rw [← smul_add, show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, show 2 * (m + 1) = 2 * m + 2 by
    ring]
  simp only [Finset.sum_range_succ, e1, e2]
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, e3]
  congr 1
  module

/-- Mean over `±R` of the displaced term of degree `j`, without its scalar part. -/
def mean (A B : Module.End ℂ D) (j : ℕ) (R : ℝ) (v : D) : D :=
  (1 / 2 : ℂ) • (shifted A B j R v + shifted A B j (-(R : ℂ)) v) - (R : ℂ) ^ (2 * j) • v

/-- **One term, two displacements.** -/
theorem tendsto_mean_two (A B : Module.End ℂ D) (m : ℕ) (v : D) :
    Tendsto (fun R : ℝ => ((R : ℂ) ^ (2 * m))⁻¹ • mean A B (m + 1) R v) atTop
      (𝓝 (quad A B (m + 1) v)) := by
  have h := tendsto_mean (fun i => (poly A B (m + 1)).coeff i v) m
  rw [coeff_quad, coeff_top] at h
  refine h.congr fun R => ?_
  rw [mean, shifted_eq, shifted_eq, Module.End.one_apply]

/-- **Any polynomial of degree `k = m + 1`, two displacements**: the lower terms disappear. -/
theorem tendsto_poly_two (A B : Module.End ℂ D) (c : ℕ → ℂ) (m : ℕ) (v : D) :
    Tendsto (fun R : ℝ => ((R : ℂ) ^ (2 * m))⁻¹ •
      ∑ j ∈ Finset.range (m + 2), c j • mean A B j R v) atTop
      (𝓝 (c (m + 1) • quad A B (m + 1) v)) := by
  have hlow : ∀ j ∈ Finset.range (m + 1), Tendsto (fun R : ℝ =>
      c j • (((R : ℂ) ^ (2 * m))⁻¹ • mean A B j R v)) atTop (𝓝 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    cases j with
    | zero =>
      have e : ∀ R : ℝ, mean A B 0 R v = 0 := by
        intro R
        simp only [mean, shifted, pow_zero, mul_one, mul_zero, Module.End.one_apply]
        module
      simp [e]
    | succ l =>
      have h1 := tendsto_mean_two A B l v
      have h2 : Tendsto (fun R : ℝ => ((R ^ (2 * (m - l)))⁻¹ : ℝ)) atTop (𝓝 0) :=
        (tendsto_pow_atTop (by omega)).inv_tendsto_atTop
      have h3 := (((Complex.continuous_ofReal.tendsto 0).comp h2).smul h1).const_smul (c (l + 1))
      rw [Complex.ofReal_zero, zero_smul, smul_zero] at h3
      refine h3.congr fun R => ?_
      have e : (R : ℂ) ^ (2 * m) = (R : ℂ) ^ (2 * (m - l)) * (R : ℂ) ^ (2 * l) := by
        rw [← pow_add]; congr 1; omega
      simp only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_pow]
      rw [e, mul_inv, smul_smul (((R : ℂ) ^ (2 * (m - l)))⁻¹)]
  have h := (tendsto_finsetSum _ hlow).add ((tendsto_mean_two A B m v).const_smul (c (m + 1)))
  rw [Finset.sum_const_zero, zero_add] at h
  refine h.congr fun R => ?_
  rw [Finset.sum_range_succ _ (m + 1), smul_add, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  · exact smul_comm _ _ _

/-- A displacement by `iR` is a displacement by `R` of the pair `(i A, -i B)`. -/
theorem shifted_I (A B : Module.End ℂ D) (j : ℕ) (r : ℂ) :
    (A + algebraMap ℂ _ (-(Complex.I * r))) ^ j * (B + algebraMap ℂ _ (Complex.I * r)) ^ j
      = shifted (Complex.I • A) (-Complex.I • B) j r := by
  have h1 : Complex.I • A + algebraMap ℂ _ r
      = Complex.I • (A + algebraMap ℂ (Module.End ℂ D) (-(Complex.I * r))) := by
    rw [smul_add, Algebra.smul_def Complex.I (algebraMap ℂ (Module.End ℂ D) _), ← map_mul]
    congr 2
    linear_combination r * Complex.I_mul_I
  have h2 : -Complex.I • B + algebraMap ℂ _ r
      = -Complex.I • (B + algebraMap ℂ (Module.End ℂ D) (Complex.I * r)) := by
    rw [smul_add, Algebra.smul_def (-Complex.I) (algebraMap ℂ (Module.End ℂ D) _), ← map_mul]
    congr 2
    linear_combination r * Complex.I_mul_I
  rw [shifted, h1, h2, _root_.smul_pow, _root_.smul_pow, smul_mul_smul_comm, ← mul_pow]
  simp

/-- **Any polynomial of degree `k = m + 1`, four displacements** `±R, ±iR`: only `k² AB` is left. -/
theorem tendsto_poly_four (A B : Module.End ℂ D) (c : ℕ → ℂ) (m : ℕ) (v : D) :
    Tendsto (fun R : ℝ => (1 / 2 : ℂ) • (((R : ℂ) ^ (2 * m))⁻¹ •
        ∑ j ∈ Finset.range (m + 2), c j • mean A B j R v +
      ((R : ℂ) ^ (2 * m))⁻¹ •
        ∑ j ∈ Finset.range (m + 2), c j • mean (Complex.I • A) (-Complex.I • B) j R v)) atTop
      (𝓝 ((c (m + 1) * (m + 1) ^ 2) • (A * B) v)) := by
  have h := ((tendsto_poly_two A B c m v).add
    (tendsto_poly_two (Complex.I • A) (-Complex.I • B) c m v)).const_smul (1 / 2 : ℂ)
  convert h using 2
  have e1 : (Complex.I • A) * (-Complex.I • B) = A * B := by
    rw [smul_mul_smul_comm]; simp
  have e2 : (Complex.I • A) ^ 2 = -A ^ 2 := by rw [_root_.smul_pow, Complex.I_sq, neg_one_smul]
  have e3 : (-Complex.I • B) ^ 2 = -B ^ 2 := by
    rw [_root_.smul_pow, neg_sq, Complex.I_sq, neg_one_smul]
  rw [quad, quad, e1, e2, e3]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply]
  push_cast
  module

end Generators

/-- The cubic term of a translated even power is nonzero for `k ≥ 2` and `a ≠ 0`. -/
theorem cubic_ne_zero {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : a ≠ 0) :
    (((X + C a) ^ (2 * k) : ℝ[X])).coeff 3 ≠ 0 := by
  rw [coeff_X_add_C_pow]
  exact mul_ne_zero (pow_ne_zero _ ha) (by exact_mod_cast (Nat.choose_pos (by omega)).ne')

section Closure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `V` is approximated, up to a phase and on every finite set of vectors, by evolutions of
arbitrarily short duration; `Reach t` is the set of evolutions of duration `t`. -/
def Fast (Reach : ℝ → Set (E →ₗᵢ[ℂ] E)) (V : E →ₗᵢ[ℂ] E) : Prop :=
  ∀ η > 0, ∀ ε > 0, ∀ s : Finset E, ∃ t, 0 ≤ t ∧ t < η ∧ ∃ U ∈ Reach t, ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ x ∈ s, ‖U x - c • V x‖ < ε

variable {Reach : ℝ → Set (E →ₗᵢ[ℂ] E)}

/-- **Products of fast gates are fast.** -/
theorem Fast.comp (hR : ∀ t r, ∀ U ∈ Reach t, ∀ V ∈ Reach r, V.comp U ∈ Reach (t + r))
    {V W : E →ₗᵢ[ℂ] E} (hV : Fast Reach V) (hW : Fast Reach W) : Fast Reach (W.comp V) := by
  classical
  intro η hη ε hε s
  obtain ⟨t, ht0, ht, U, hU, c, hc, h1⟩ := hV (η / 2) (by linarith) (ε / 2) (by linarith) s
  obtain ⟨r, hr0, hr, U', hU', d, hd, h2⟩ :=
    hW (η / 2) (by linarith) (ε / 2) (by linarith) (s.image V)
  refine ⟨t + r, by linarith, by linarith, U'.comp U, hR t r U hU U' hU', c * d,
    by rw [norm_mul, hc, hd, one_mul], fun x hx => ?_⟩
  have h3 := h2 (V x) (Finset.mem_image_of_mem V hx)
  have e : (U'.comp U) x - (c * d) • (W.comp V) x
      = U' (U x - c • V x) + c • (U' (V x) - d • W (V x)) := by
    simp only [LinearIsometry.coe_comp, Function.comp_apply, map_sub, map_smul]
    module
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [U'.norm_map, norm_smul, hc, one_mul]
  linarith [h1 x hx]

/-- **Strong limits of fast gates are fast.** -/
theorem Fast.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {V : ι → E →ₗᵢ[ℂ] E}
    {W : E →ₗᵢ[ℂ] E} (hV : ∀ i, Fast Reach (V i))
    (h : ∀ x, Tendsto (fun i => V i x) l (𝓝 (W x))) : Fast Reach W := by
  intro η hη ε hε s
  have h1 : ∀ᶠ i in l, ∀ x ∈ s, ‖V i x - W x‖ < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro x _
    have := (tendsto_iff_norm_sub_tendsto_zero.1 (h x)).eventually_lt_const (half_pos hε)
    exact this
  obtain ⟨i, hi⟩ := h1.exists
  obtain ⟨t, ht0, ht, U, hU, c, hc, h2⟩ := hV i η hη (ε / 2) (by linarith) s
  refine ⟨t, ht0, ht, U, hU, c, hc, fun x hx => ?_⟩
  have e : U x - c • W x = (U x - c • V i x) + c • (V i x - W x) := by module
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, hc, one_mul]
  linarith [h2 x hx, hi x hx]

end Closure

end QSL.NoFloorSteps
