/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Sign of the correction by one source

Obtains the sign and the drop per unit of insertion in a bipartite matrix. The curve of zeros is
deduced from hypotheses of sign and continuity. The numerical bounds of the derivatives are
justified separately.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX.Radiative

open Set Finset

/-- Finite real signed spectrum seen by an active state. Only the vanishing
first moment is used. A zero eigenvalue is allowed. -/
structure Spectrum (ι : Type*) [Fintype ι] where
  mass : ι → ℝ
  weight : ι → ℝ
  balance : ∑ i, weight i * mass i = 0

variable {ι : Type*} [Fintype ι]

/-- Odd active propagator at positive squared Euclidean momentum. -/
def odd (p : Spectrum ι) (s : ℝ) : ℝ :=
  ∑ i, p.weight i * p.mass i / (s + p.mass i ^ 2)

/-- The logarithmic kernel with its removable singularity filled in.
At zero mass only the product with the cubic factor is used. -/
def form (x y : ℝ) : ℝ := if x = y then 1 else Real.log (x / y) / (x / y - 1)

/-- Spectral sum for a single boson of squared mass y. -/
def term (p : Spectrum ι) (y : ℝ) : ℝ :=
  ∑ i, p.weight i * p.mass i ^ 3 * form (p.mass i ^ 2) y

/-- The neutral one-doublet active-block correction. h, z and v are masses. -/
def correction (p : Spectrum ι) (h z v : ℝ) : ℝ :=
  (term p (h ^ 2) + 3 * term p (z ^ 2)) / (16 * Real.pi ^ 2 * v ^ 2)

def pole (m w y u : ℝ) : ℝ :=
  w * m ^ 3 * y * ((m ^ 2 - y) * u + y)⁻¹

private theorem pole_cont (m w : ℝ) {y : ℝ} (hy : 0 < y) :
    ContinuousOn (pole m w y) (Icc 0 1) := by
  by_cases hm : m = 0
  · unfold pole
    simp only [hm, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_mul]
    exact continuousOn_const
  unfold pole
  refine continuousOn_const.mul ((continuousOn_const.mul (continuousOn_id' _)).add
    continuousOn_const |>.inv₀ ?_)
  intro u hu
  change (m ^ 2 - y) * u + y ≠ 0
  have hm' : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  rcases eq_or_lt_of_le hu.1 with h | h
  · simp [← h, hy.ne']
  · exact ne_of_gt (by nlinarith only [mul_pos hm' h, mul_nonneg hy.le (sub_nonneg.mpr hu.2)])

private theorem pole_integral (m w : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ u in (0 : ℝ)..1, pole m w y u) = w * m ^ 3 * form (m ^ 2) y := by
  by_cases hm : m = 0
  · simp [pole, hm]
  have hm' : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  by_cases he : m ^ 2 = y
  · simp only [pole, form, he, ite_true, sub_self, zero_mul, zero_add]
    rw [intervalIntegral.integral_const]
    simp [hy.ne']
  unfold pole
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (fun x : ℝ => x⁻¹) (sub_ne_zero.mpr he) y,
    mul_zero, zero_add, mul_one, sub_add_cancel, integral_inv_of_pos hy hm', smul_eq_mul,
    form, ite_eq_right he, div_sub_one hy.ne']
  field_simp

/-- Parameter integral on a compact interval. -/
def density (p : Spectrum ι) (y u : ℝ) : ℝ :=
  ∑ i, pole (p.mass i) (p.weight i) y u

theorem density_cont (p : Spectrum ι) {y : ℝ} (hy : 0 < y) :
    ContinuousOn (density p y) (Icc 0 1) :=
  continuousOn_finsetSum _ fun i _ => pole_cont (p.mass i) (p.weight i) hy

/-- Integrating the compact density recovers the logarithmic spectral sum exactly. -/
theorem integral_density (p : Spectrum ι) {y : ℝ} (hy : 0 < y) :
    (∫ u in (0 : ℝ)..1, density p y u) = term p y := by
  unfold density term
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => pole_integral _ _ hy
  · exact fun i _ => (pole_cont _ _ hy).intervalIntegrable_of_Icc zero_le_one

private theorem pole_eq (m w y : ℝ) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u)
    (hus : u * s = y * (1 - u)) :
    pole m w y u = y / u * (w * m - s * (w * m / (s + m ^ 2))) := by
  by_cases hm : m = 0
  · simp [pole, hm]
  have hm' : 0 < s + m ^ 2 := by positivity
  have he : (m ^ 2 - y) * u + y = u * (s + m ^ 2) := by linarith only [hus]
  unfold pole
  rw [he]
  field_simp
  ring

/-- Compactified Stieltjes identity, valid also at the endpoint u = 1. -/
theorem density_eq (p : Spectrum ι) {s u y : ℝ} (hs : 0 ≤ s) (hu : 0 < u)
    (hus : u * s = y * (1 - u)) :
    density p y u = -(y / u * s) * odd p s := by
  unfold density odd
  simp_rw [pole_eq _ _ _ hs hu hus]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, p.balance, ← Finset.mul_sum]
  ring

variable {p q : Spectrum ι} {c d h z v : ℝ}

private theorem term_compare {y : ℝ} (hy : 0 < y)
    (hle : ∀ s : ℝ, 0 < s → c * odd p s ≤ d * odd q s)
    (hlt : ∃ s : ℝ, 0 < s ∧ c * odd p s < d * odd q s) :
    d * term q y < c * term p y := by
  rw [← integral_density q hy, ← integral_density p hy,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (continuousOn_const.mul (density_cont _ hy))
      (continuousOn_const.mul (density_cont _ hy))
  · intro u hu
    change d * density q y u ≤ c * density p y u
    let s := y * (1 - u) / u
    have hu' := hu.1
    have hs : 0 ≤ s := div_nonneg (mul_nonneg hy.le (sub_nonneg.mpr hu.2)) hu'.le
    have hus : u * s = y * (1 - u) := mul_div_cancel₀ _ hu'.ne'
    rw [density_eq _ hs hu' hus, density_eq _ hs hu' hus, mul_left_comm d, mul_left_comm c]
    rcases eq_or_lt_of_le hs with hz | hz
    · simp [← hz]
    exact mul_le_mul_of_nonpos_left (hle s hz) (neg_nonpos.mpr (by positivity))
  · obtain ⟨s, hs, hs'⟩ := hlt
    let u := y / (s + y)
    have hu : 0 < u := by unfold u; positivity
    have hus : u * s = y * (1 - u) := by unfold u; field_simp; ring
    refine ⟨u, ⟨hu.le, (div_le_one (by positivity : 0 < s + y)).mpr (by linarith)⟩, ?_⟩
    change d * density q y u < c * density p y u
    rw [density_eq _ hs.le hu hus, density_eq _ hs.le hu hus, mul_left_comm d, mul_left_comm c]
    exact mul_lt_mul_of_neg_left hs' (neg_lt_zero.mpr (by positivity))

/-- The order of scaled propagators is reversed by the spectral loop.
Strict separation at one positive momentum suffices. -/
theorem correction_compare (hh : 0 < h) (hz : 0 < z) (hv : 0 < v)
    (hle : ∀ s : ℝ, 0 < s → c * odd p s ≤ d * odd q s)
    (hlt : ∃ s : ℝ, 0 < s ∧ c * odd p s < d * odd q s) :
    d * correction q h z v < c * correction p h z v := by
  unfold correction
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith only [term_compare (pow_pos hh 2) hle hlt, term_compare (pow_pos hz 2) hle hlt]

/-- Either sign of the odd propagator gives the opposite sign of the loop. -/
theorem spectral_sign (hh : 0 < h) (hz : 0 < z) (hv : 0 < v)
    (hle : ∀ s : ℝ, 0 < s → 0 ≤ d * odd p s)
    (hlt : ∃ s : ℝ, 0 < s ∧ 0 < d * odd p s) :
    d * correction p h z v < 0 := by
  simpa only [zero_mul] using
    (correction_compare (p := p) (q := p) (c := 0) (d := d) hh hz hv
      (by simpa only [zero_mul] using hle) (by simpa only [zero_mul] using hlt))

variable [DecidableEq ι]

/-- Matrix algebra of the single diagonal insertion, using just two inverse
equations and symmetry of the unperturbed cross entry. -/
theorem rank_one {A R S : Matrix ι ι ℂ} {i j : ι} {r : ℝ}
    (hR : R * A = 1) (hS : (A + Matrix.single j j (r : ℂ)) * S = 1)
    (hsym : R j i = R i j) (hdiag : (R j j).re = 0) :
    S i i = R i i + (-(r : ℂ) * (R i j) ^ 2) / (1 + r * R j j) := by
  have he : S + R * Matrix.single j j (r : ℂ) * S = R := by
    calc
      _ = R * ((A + Matrix.single j j (r : ℂ)) * S) := by
        rw [← Matrix.mul_assoc, Matrix.mul_add, hR, Matrix.add_mul, Matrix.one_mul]
      _ = R := by rw [hS, Matrix.mul_one]
  have entry (k : ι) : S k i + R k j * (r : ℂ) * S j i = R k i := by
    have hr := congrArg (fun M : Matrix ι ι ℂ => M k i) he
    rw [Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single j] at hr
    · simpa only [Matrix.mul_single_apply_same] using hr
    · intro l _ hl
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl, zero_mul]
    · simp
  have hne : 1 + (r : ℂ) * R j j ≠ 0 := by
    intro heq
    have h := congrArg Complex.re heq
    simp [Complex.mul_re, hdiag] at h
  have hx := entry j
  rw [hsym] at hx
  rw [← sub_eq_iff_eq_add', eq_div_iff hne]
  linear_combination (1 + (r : ℂ) * R j j) * entry i - (r : ℂ) * R i j * hx

/-- Unperturbed Euclidean inverse problem for a real symmetric mass matrix. -/
def shifted (M : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℂ :=
  fun i j => (M i j : ℂ) + if i = j then Real.sqrt s * Complex.I else 0

/-- Two sites in a real bipartite matrix, with one momentum witnessing communication. -/
structure Axis (ι : Type*) [Fintype ι] [DecidableEq ι] where
  M : Matrix ι ι ℝ
  R : ℝ → Matrix ι ι ℂ
  i : ι
  j : ι
  side : ι → Bool
  symm : ∀ i j, M j i = M i j
  bipartite : ∀ i j, side i = side j → M i j = 0
  inverse : ∀ s : ℝ, 0 < s → R s * shifted M s = 1
  witness : ∃ s : ℝ, 0 < s ∧ R s i j ≠ 0

/-- Whether the insertion is on the same side as the active coordinate. -/
def same (a : Axis ι) : Bool := decide (a.side a.i = a.side a.j)

private theorem inverse_symm (a : Axis ι) {s : ℝ} (hs : 0 < s) :
    (a.R s).transpose = a.R s ∧ shifted a.M s * a.R s = 1 := by
  have hA : (shifted a.M s).transpose = shifted a.M s := by
    ext i j : 1
    change (a.M j i : ℂ) + _ = (a.M i j : ℂ) + _
    simp only [a.symm i j, eq_comm (a := j) (b := i)]
  have he := congrArg Matrix.transpose (a.inverse s hs)
  rw [Matrix.transpose_mul, Matrix.transpose_one, hA] at he
  have hR : (a.R s).transpose = a.R s := by
    calc
      _ = a.R s * (shifted a.M s * (a.R s).transpose) := by
        rw [← Matrix.mul_assoc, a.inverse s hs, Matrix.one_mul]
      _ = _ := by rw [he, Matrix.mul_one]
  rw [hR] at he
  exact ⟨hR, he⟩

private theorem conjugate_inverse (a : Axis ι) {s : ℝ} (hs : 0 < s) :
    (a.R s).map (starRingEnd ℂ) * (shifted a.M s).map (starRingEnd ℂ) = 1 := by
  rw [← Matrix.map_mul, a.inverse s hs, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The diagonal of the inverse is imaginary. Across the two sides the
entries are real, and within each side they are imaginary. -/
theorem inverse_parity (a : Axis ι) {s : ℝ} (hs : 0 < s) (i j : ι) :
    if a.side i = a.side j then (a.R s i j).re = 0 else (a.R s i j).im = 0 := by
  let d : ι → ℂ := fun u => if a.side u then 1 else -1
  let J := Matrix.diagonal d
  let A := shifted a.M s
  let bar := starRingEnd ℂ
  have hJ : J * A = -(A.map bar * J) := by
    ext u v : 1
    rw [Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal, Matrix.map_apply]
    by_cases h : a.side u = a.side v
    · by_cases huv : u = v
      · simp [A, shifted, bar, a.bipartite v v rfl, huv, mul_comm]
      · simp [A, shifted, bar, a.bipartite u v h, huv]
    · have huv : u ≠ v := fun h' => h (congrArg _ h')
      have h' : d u = -d v := by
        unfold d
        cases hu : a.side u <;> cases hv : a.side v <;> simp_all
      simp [A, shifted, bar, huv, h', mul_comm]
  have hR : (a.R s).map bar * J = -(J * a.R s) := by
    calc
      _ = (a.R s).map bar * ((J * A) * a.R s) := by
        rw [Matrix.mul_assoc, (inverse_symm a hs).2, Matrix.mul_one]
      _ = _ := by
        rw [hJ, neg_mul, mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          conjugate_inverse a hs, Matrix.one_mul]
  have hh := congrArg (fun U : Matrix ι ι ℂ => U i j) hR
  rw [Matrix.mul_diagonal, Matrix.neg_apply, Matrix.diagonal_mul, Matrix.map_apply] at hh
  have hre := congrArg Complex.re hh
  have him := congrArg Complex.im hh
  unfold d at hre him
  cases hi : a.side i <;> cases hj : a.side j <;>
    simp [hi, hj, bar] at hre him ⊢ <;> linarith

private theorem diag_ne (a : Axis ι) {s : ℝ} (hs : 0 < s) (hx : a.R s a.i a.j ≠ 0) :
    a.R s a.j a.j ≠ 0 := by
  let A := shifted a.M s
  let R := a.R s
  let bar := starRingEnd ℂ
  let k := (2 : ℂ) * Real.sqrt s * Complex.I
  have hk : k ≠ 0 := by unfold k; exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne')) Complex.I_ne_zero
  have hA : A - A.map bar = k • (1 : Matrix ι ι ℂ) := by
    ext i j : 1
    by_cases hij : i = j <;> simp [A, shifted, bar, k, hij]
    ring
  have h : R.map bar - R = k • (R.map bar * R) := by
    calc
      _ = R.map bar * (A - A.map bar) * R := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, (inverse_symm a hs).2,
          Matrix.mul_one, conjugate_inverse a hs, Matrix.one_mul]
      _ = _ := by rw [hA, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have e := congrArg (fun U : Matrix ι ι ℂ => U a.j a.j) h
  intro hz
  change R a.j a.j = 0 at hz
  simp only [Matrix.sub_apply, Matrix.map_apply, hz, map_zero, sub_zero, Matrix.smul_apply,
    smul_eq_mul] at e
  have hzero := (mul_eq_zero.mp e.symm).resolve_left hk
  have hr := congrArg Complex.re hzero
  rw [Matrix.mul_apply, Complex.re_sum, Complex.zero_re] at hr
  have hsym (i j : ι) : R i j = R j i :=
    congrArg (fun U : Matrix ι ι ℂ => U j i) (inverse_symm a hs).1
  have hpos : 0 < ∑ i, Complex.normSq (R i a.j) :=
    Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨a.i, mem_univ _, Complex.normSq_pos.mpr hx⟩
  apply hpos.ne'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hr
  rw [Matrix.map_apply, hsym a.j i, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

/-- Connect a measured spectrum to the inverse after the insertion.
The update and its sign will follow from these inverse and readout equations. -/
def realizes (a : Axis ι) (p : Spectrum ι) (r : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ S : Matrix ι ι ℂ,
    (shifted a.M s + Matrix.single a.j a.j (r : ℂ)) * S = 1 ∧ odd p s = (S a.i a.i).re

/-- An orthogonal diagonalisation at distinct sites produces the required
first-moment cancellation, also for zero or repeated eigenvalues. -/
def eigenSpectrum (a : Axis ι) (r : ℝ) (U : Matrix ι ι ℝ) (m : ι → ℝ)
    (hne : a.i ≠ a.j) (hu : U * U.transpose = 1)
    (he : (a.M + Matrix.single a.j a.j r) * U = U * Matrix.diagonal m) :
    Spectrum ι where
  mass := m
  weight := fun k => U a.i k ^ 2
  balance := by
    have h := congrArg (fun W : Matrix ι ι ℝ => (W * U.transpose) a.i a.i) he
    rw [Matrix.mul_assoc, hu, Matrix.mul_one, Matrix.add_apply, a.bipartite _ _ rfl,
      Matrix.single_apply, ite_eq_right (fun h => hne h.1.symm), zero_add, Matrix.mul_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h.symm
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring

/-- Spectral readout follows from the real eigenbasis without extra assumptions
on the resolvent of the perturbed matrix. -/
theorem realizes_eigen (a : Axis ι) (r : ℝ) (U : Matrix ι ι ℝ) (m : ι → ℝ)
    (hne : a.i ≠ a.j) (hu : U * U.transpose = 1)
    (he : (a.M + Matrix.single a.j a.j r) * U = U * Matrix.diagonal m) :
    realizes a (eigenSpectrum a r U m hne hu he) r := by
  intro s hs
  let V : Matrix ι ι ℂ := fun i j => U i j
  let W := a.M + Matrix.single a.j a.j r
  let B := shifted a.M s + Matrix.single a.j a.j (r : ℂ)
  let z : ι → ℂ := fun k => m k + Real.sqrt s * Complex.I
  let L := Matrix.diagonal fun k => (z k)⁻¹
  have hV : V * V.transpose = 1 := by
    ext i j : 1
    have e := congrArg (fun X : Matrix ι ι ℝ => (X i j : ℂ)) hu
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    by_cases h : i = j <;> simpa [V, Matrix.mul_apply, Matrix.one_apply, h] using e
  have hB : B = W.map Complex.ofReal +
      Matrix.diagonal (fun _ => (Real.sqrt s : ℂ) * Complex.I) := by
    ext i j : 1
    simp [B, W, shifted, Matrix.single_apply, Matrix.diagonal_apply,
      add_right_comm, apply_ite Complex.ofReal]
  have hev : B * V = V * Matrix.diagonal z := by
    ext i j : 1
    rw [hB, Matrix.add_mul, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.mul_apply]
    have e := congrArg (fun X : Matrix ι ι ℝ => (X i j : ℂ)) he
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at e
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at e
    change (∑ k, (W i k : ℂ) * V k j) = V i j * m j at e
    simp only [Matrix.map_apply, e, z]
    ring
  have hL : Matrix.diagonal z * L = 1 := by
    have hz (k : ι) : z k ≠ 0 := by
      intro hk
      have hh := congrArg Complex.im hk
      simp [z, (Real.sqrt_pos.mpr hs).ne'] at hh
    unfold L
    rw [Matrix.diagonal_mul_diagonal]
    simp [hz]
  refine ⟨V * L * V.transpose, ?_, ?_⟩
  · change B * _ = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hev, Matrix.mul_assoc V, hL, Matrix.mul_one, hV]
  · unfold odd
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold L
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp [eigenSpectrum, z, V, Complex.mul_re, Complex.inv_re, Complex.normSq_apply,
      ← pow_two, Real.sq_sqrt hs.le, add_comm s]
    ring

/-- Positive orientation on the active side, negative across the partition. -/
def orientation (same : Bool) : ℝ := if same then 1 else -1

private theorem update_re {w x y : ℂ} {same : Bool} (r : ℝ)
    (hw : w.re = 0) (hy : y.re = 0) (hx : if same then x.re = 0 else x.im = 0) :
    orientation same * (w + (-(r : ℂ) * x ^ 2) / (1 + r * y)).re =
      r * Complex.normSq x / (1 + r ^ 2 * Complex.normSq y) := by
  cases same <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hx
  all_goals
    simp [orientation, Complex.div_re, Complex.normSq_apply, pow_two, hw, hy, hx]
    ring

variable {a : Axis ι} {r t s : ℝ}

/-- The sign and the exact damping denominator are consequences of the update. -/
theorem axis_formula (hp : realizes a p r) (hs : 0 < s) :
    orientation (same a) * odd p s =
      r * Complex.normSq (a.R s a.i a.j) / (1 + r ^ 2 * Complex.normSq (a.R s a.j a.j)) := by
  obtain ⟨S, hS, hread⟩ := hp s hs
  have sym : a.R s a.j a.i = a.R s a.i a.j :=
    congrArg (fun U : Matrix ι ι ℂ => U a.i a.j) (inverse_symm a hs).1
  have diag (i : ι) : (a.R s i i).re = 0 := by simpa using inverse_parity a hs i i
  rw [hread, rank_one (a.inverse s hs) hS sym (diag a.j)]
  apply update_re r (diag a.i) (diag a.j)
  simpa only [same, decide_eq_true_eq] using inverse_parity a hs a.i a.j

private theorem unit_formula (hp : realizes a p r) (hr : 0 < r) (hs : 0 < s) :
    orientation (same a) / r * odd p s =
      Complex.normSq (a.R s a.i a.j) / (1 + r ^ 2 * Complex.normSq (a.R s a.j a.j)) := by
  rw [div_mul_eq_mul_div, axis_formula hp hs, div_right_comm, mul_div_cancel_left₀ _ hr.ne']

/-- The loop is strictly negative on the active side and strictly positive across it. -/
theorem axis_sign (hp : realizes a p r) (hr : 0 < r) (hh : 0 < h) (hz : 0 < z) (hv : 0 < v) :
    orientation (same a) * correction p h z v < 0 := by
  apply spectral_sign hh hz hv
  · intro s hs
    rw [axis_formula hp hs]
    have hn := Complex.normSq_nonneg (a.R s a.i a.j)
    have hd := Complex.normSq_nonneg (a.R s a.j a.j)
    positivity
  · obtain ⟨s, hs, hc⟩ := a.witness
    have hd := diag_ne a hs hc
    refine ⟨s, hs, ?_⟩
    rw [axis_formula hp hs]
    have hn := Complex.normSq_pos.mpr hc
    have hy := Complex.normSq_pos.mpr hd
    positivity

private theorem unit_abs (hp : realizes a p r) (hr : 0 < r)
    (hh : 0 < h) (hz : 0 < z) (hv : 0 < v) :
    orientation (same a) / r * correction p h z v = -(|correction p h z v| / r) := by
  have hsgn := axis_sign hp hr hh hz hv
  have e : |orientation (same a)| = 1 := by unfold orientation; split <;> simp
  rw [div_mul_eq_mul_div, ← neg_div]
  have hmul := abs_of_neg hsgn
  rw [abs_mul, e, one_mul] at hmul
  rw [hmul, neg_neg]

/-- Strict decrease of the absolute loop correction per unit insertion.
The two spectra may have different masses and active weights. -/
theorem axis_drop (hp : realizes a p r) (hq : realizes a q t) (hr : 0 < r) (hrt : r < t)
    (hh : 0 < h) (hz : 0 < z) (hv : 0 < v) :
    |correction q h z v| / t < |correction p h z v| / r := by
  have ht := hr.trans hrt
  rw [← neg_lt_neg_iff, ← unit_abs hp hr hh hz hv, ← unit_abs hq ht hh hz hv]
  apply correction_compare hh hz hv
  · intro s hs
    rw [unit_formula hq ht hs, unit_formula hp hr hs]
    have hd := Complex.normSq_nonneg (a.R s a.j a.j)
    exact div_le_div_of_nonneg_left (Complex.normSq_nonneg _) (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right (by nlinarith : r ^ 2 ≤ t ^ 2) hd) _)
  · obtain ⟨s, hs, hc⟩ := a.witness
    have hd := diag_ne a hs hc
    refine ⟨s, hs, ?_⟩
    rw [unit_formula hq ht hs, unit_formula hp hr hs]
    have hy := Complex.normSq_pos.mpr hd
    exact div_lt_div_of_pos_left (Complex.normSq_pos.mpr hc) (by positivity)
      (add_lt_add_right (mul_lt_mul_of_pos_right (by nlinarith : r ^ 2 < t ^ 2) hy) _)

/-- Conditional interpretation of a rectangle certificate for the integral
before multiplication by the negative electroweak prefactor. The derivative
signs are required only on the interiors of the corresponding slices. -/
theorem unique_curve {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (F : ℝ → ℝ → ℝ) (ho : F 0 0 = 0) (he : 0 ≤ F A B)
    (ha : ∀ b ∈ Icc 0 B, ContinuousOn (fun a => F a b) (Icc 0 A) ∧
      ∀ a ∈ Ioo 0 A, 0 < deriv (fun x => F x b) a)
    (hb : ∀ a ∈ Icc 0 A, ContinuousOn (F a) (Icc 0 B) ∧
      ∀ b ∈ Ioo 0 B, deriv (F a) b < 0) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ StrictMonoOn f (Icc 0 B) ∧ ContinuousOn f (Icc 0 B) ∧
      ∀ b ∈ Icc 0 B, f b ∈ Icc 0 A ∧ ∀ a ∈ Icc 0 A, F a b = 0 ↔ a = f b := by
  have up (b : ℝ) (h : b ∈ Icc 0 B) :
      StrictMonoOn (fun a => F a b) (Icc 0 A) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 A) (ha b h).1 (by
      rw [interior_Icc]
      exact (ha b h).2)
  have dn (a : ℝ) (h : a ∈ Icc 0 A) : StrictAntiOn (F a) (Icc 0 B) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 B) (hb a h).1 (by
      rw [interior_Icc]
      exact (hb a h).2)
  have hex (b : ℝ) (h : b ∈ Icc 0 B) : ∃ a ∈ Icc 0 A, F a b = 0 := by
    have hl := (dn 0 (left_mem_Icc.mpr hA)).antitoneOn (left_mem_Icc.mpr hB) h h.1
    have hr := (dn A (right_mem_Icc.mpr hA)).antitoneOn h (right_mem_Icc.mpr hB) h.2
    exact intermediate_value_Icc hA (ha b h).1 ⟨hl.trans_eq ho, he.trans hr⟩
  have hex' (b : ℝ) : ∃ a : ℝ, b ∈ Icc 0 B → a ∈ Icc 0 A ∧ F a b = 0 := by
    by_cases h : b ∈ Icc 0 B
    · obtain ⟨a, ha', he'⟩ := hex b h
      exact ⟨a, fun _ => ⟨ha', he'⟩⟩
    exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using hex'
  refine ⟨f, (up 0 (left_mem_Icc.mpr hB)).injOn (hf 0 (left_mem_Icc.mpr hB)).1
    (left_mem_Icc.mpr hA) ((hf 0 (left_mem_Icc.mpr hB)).2.trans ho.symm), ?_, ?_, ?_⟩
  · intro b hb' c hc' hbc
    have hlt := dn (f b) (hf b hb').1 hb' hc' hbc
    by_contra! hle
    have hs := (up c hc').monotoneOn (hf c hc').1 (hf b hb').1 hle
    change F (f c) c ≤ F (f b) c at hs
    rw [(hf b hb').2] at hlt
    rw [(hf c hc').2] at hs
    exact hlt.not_ge hs
  · intro b h
    apply tendsto_order.mpr
    constructor
    · intro x hx
      rcases lt_or_ge x 0 with hx0 | hx0
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact hx0.trans_le (hf y hy).1.1
      have hxA : x ∈ Icc 0 A := ⟨hx0, hx.le.trans (hf b h).1.2⟩
      have hxF : F x b < 0 := (up b h hxA (hf b h).1 hx).trans_eq (hf b h).2
      filter_upwards [self_mem_nhdsWithin, ((hb x hxA).1 b h).eventually
        (gt_mem_nhds hxF)] with y hy hy'
      exact ((up y hy).lt_iff_lt hxA (hf y hy).1).mp (hy'.trans_eq (hf y hy).2.symm)
    · intro x hx
      rcases lt_or_ge A x with hxA | hxA
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hf y hy).1.2.trans_lt hxA
      have hx0 : x ∈ Icc 0 A := ⟨(hf b h).1.1.trans hx.le, hxA⟩
      have hxF : 0 < F x b := (hf b h).2.symm.trans_lt (up b h (hf b h).1 hx0 hx)
      filter_upwards [self_mem_nhdsWithin, ((hb x hx0).1 b h).eventually
        (lt_mem_nhds hxF)] with y hy hy'
      exact ((up y hy).lt_iff_lt (hf y hy).1 hx0).mp ((hf y hy).2.trans_lt hy')
  · intro b h
    refine ⟨(hf b h).1, fun a ha' => ⟨fun h' =>
      (up b h).injOn ha' (hf b h).1 (h'.trans (hf b h).2.symm), ?_⟩⟩
    rintro rfl
    exact (hf b h).2

end GHUX.Radiative
