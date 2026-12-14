/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Inversion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.LinearCombination

/-!
# From the mass block to the measured response

Computes the two entries of the resolvent and applies the inversion of two moduli to an active
direction with a finite sterile block in Takagi coordinates.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX.Channel

open Finset
open scoped Matrix ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (c : GHUX.Channel ι)
variable {s t y z : ℝ}

/-- The active coordinate is none. Each sterile coordinate is some i. -/
def mass (y : ℝ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | none, none => 0
    | some l, none | none, some l => (√y : ℂ) * c.v l
    | some l, some r => if l = r then (c.b l : ℂ) else 0

/-- The positive shift of the Gram matrix. -/
def normal (s y : ℝ) : Matrix (Option ι) (Option ι) ℂ :=
  (s : ℂ) • 1 + (c.mass y)ᴴ * c.mass y

/-- The active matrix element of the lepton-number-violating amplitude. -/
def matrixAmp (s y : ℝ) : ℂ := ((c.normal s y)⁻¹ * (c.mass y)ᴴ) none none

/-- Full matrix response, before proving that this entry is real. -/
def matrixResponse (s y : ℝ) : ℂ :=
  ((c.mass y)ᴴ * c.mass y * (c.normal s y)⁻¹) none none

/-- Positivity rules out the singular branch of the Mathlib matrix inverse. -/
theorem normal_isUnit (hs : 0 < s) (y : ℝ) : IsUnit (c.normal s y) :=
  ((Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hs)).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self (c.mass y))).isUnit

def R (s y : ℝ) := (c.normal s y)⁻¹
def H (s y : ℝ) := c.R s y * (c.mass y)ᴴ

private theorem left_inverse (hs : 0 < s) (y : ℝ) :
    (s : ℂ) • c.R s y + c.H s y * c.mass y = 1 := by
  have h := Matrix.nonsing_inv_mul (c.normal s y)
    ((Matrix.isUnit_iff_isUnit_det _).mp (c.normal_isUnit hs y))
  change c.R s y * ((s : ℂ) • 1 + (c.mass y)ᴴ * c.mass y) = 1 at h
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc] at h
  exact h

private theorem response_of_R (hs : 0 < s) (y : ℝ) :
    c.matrixResponse s y = 1 - (s : ℂ) * c.R s y none none := by
  have h := Matrix.mul_nonsing_inv (c.normal s y)
    ((Matrix.isUnit_iff_isUnit_det _).mp (c.normal_isUnit hs y))
  change ((s : ℂ) • 1 + (c.mass y)ᴴ * c.mass y) * c.R s y = 1 at h
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
  have e := congrArg (fun M => M none none) h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at e
  exact eq_sub_of_add_eq' e

private theorem H_none (s y : ℝ) :
    c.H s y none none =
      ∑ i, c.R s y none (some i) * ((√y : ℂ) * conj (c.v i)) := by
  rw [H, Matrix.mul_apply, Fintype.sum_option]
  simp [mass]

private theorem H_some (s y : ℝ) (i : ι) :
    c.H s y none (some i) =
      c.R s y none none * ((√y : ℂ) * conj (c.v i)) +
        c.R s y none (some i) * (c.b i : ℂ) := by
  rw [H, Matrix.mul_apply, Fintype.sum_option]
  simp [mass, apply_ite]

private theorem row_none (hs : 0 < s) (y : ℝ) :
    (s : ℂ) * c.R s y none none +
      (∑ i, c.H s y none (some i) * ((√y : ℂ) * c.v i)) = 1 := by
  have h := congrArg (fun M => M none none) (c.left_inverse hs y)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_option, Matrix.one_apply_eq] at h
  simpa [mass] using h

private theorem row_some (hs : 0 < s) (y : ℝ) (i : ι) :
    (s : ℂ) * c.R s y none (some i) +
      (c.H s y none none * ((√y : ℂ) * c.v i) + c.H s y none (some i) * (c.b i : ℂ)) = 0 := by
  have h := congrArg (fun M => M none (some i)) (c.left_inverse hs y)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_option, Matrix.one_apply] at h
  simpa [mass, mul_ite] using h

/- Eliminate one sterile coordinate from the row equations. The two products
are exactly the summands in row_none and H_none. -/
private theorem eliminate_one (hs : 0 < s) (hy : 0 ≤ y) (b : ℝ) (v A B r h : ℂ)
    (e : h = A * ((√y : ℂ) * conj v) + r * b)
    (f : (s : ℂ) * r + (B * ((√y : ℂ) * v) + h * b) = 0) :
    h * ((√y : ℂ) * v) =
      ((y : ℂ) * s * A) * ((‖v‖ ^ 2 / (s + b ^ 2) : ℝ) : ℂ) -
        ((y : ℂ) * B) * (((b / (s + b ^ 2) : ℝ) : ℂ) * v ^ 2) ∧
    r * ((√y : ℂ) * conj v) =
      (-((y : ℂ) * A)) * conj (((b / (s + b ^ 2) : ℝ) : ℂ) * v ^ 2) -
        ((y : ℂ) * B) * ((‖v‖ ^ 2 / (s + b ^ 2) : ℝ) : ℂ) := by
  have hd : (s : ℂ) + (b : ℂ) ^ 2 ≠ 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have he : (√y : ℂ) ^ 2 = (y : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hy]
  have hv : ((‖v‖ ^ 2 : ℝ) : ℂ) = conj v * v := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp only [map_mul, Complex.conj_ofReal, map_pow]
  simp only [Complex.ofReal_div, hv, Complex.ofReal_add, Complex.ofReal_pow, ← he]
  constructor
  · field_simp
    linear_combination ((√y : ℂ) * v) * ((s : ℂ) * e + (b : ℂ) * f)
  · field_simp
    linear_combination ((√y : ℂ) * conj v) * (f - (b : ℂ) * e)

private theorem reduced_system (hs : 0 < s) (hy : 0 ≤ y) :
    (s : ℂ) * (1 + (y : ℂ) * c.u s) * c.R s y none none -
      (y : ℂ) * c.g s * c.H s y none none = 1 ∧
    (y : ℂ) * conj (c.g s) * c.R s y none none +
      (1 + (y : ℂ) * c.u s) * c.H s y none none = 0 := by
  have p := fun i => eliminate_one hs hy (c.b i) (c.v i) _ _ _ _
    (c.H_some s y i) (c.row_some hs y i)
  have h₁ := c.row_none hs y
  have h₂ := c.H_none s y
  rw [sum_congr rfl (fun i _ => (p i).1), sum_sub_distrib,
    ← mul_sum, ← mul_sum, ← Complex.ofReal_sum] at h₁
  rw [sum_congr rfl (fun i _ => (p i).2), sum_sub_distrib,
    ← mul_sum, ← mul_sum, ← Complex.ofReal_sum, ← map_sum] at h₂
  unfold u g
  constructor
  · linear_combination h₁
  · linear_combination h₂

private theorem reduced_solution (hs : 0 < s) (hy : 0 ≤ y) :
    c.R s y none none = (1 + (y : ℂ) * c.u s) / ((s * c.den s y : ℝ) : ℂ) ∧
      c.H s y none none = c.amp s y := by
  have hden := Complex.ofReal_ne_zero.mpr (mul_pos hs (c.den_pos hs hy)).ne'
  have e : ((s * c.den s y : ℝ) : ℂ) =
      (s : ℂ) * (1 + (y : ℂ) * c.u s) ^ 2 + (y : ℂ) ^ 2 * c.g s * conj (c.g s) := by
    have e' : s * c.den s y = s * (1 + y * c.u s) ^ 2 + y ^ 2 * ‖c.g s‖ ^ 2 := by
      rw [c.den_eq]
      field_simp
    rw [e', mul_assoc ((y : ℂ) ^ 2), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  obtain ⟨h₁, h₂⟩ := c.reduced_system hs hy
  unfold amp
  constructor
  · rw [eq_div_iff hden, e]
    linear_combination (1 + (y : ℂ) * c.u s) * h₁ + ((y : ℂ) * c.g s) * h₂
  · rw [eq_div_iff hden, e]
    linear_combination -((y : ℂ) * conj (c.g s)) * h₁ +
      (s : ℂ) * (1 + (y : ℂ) * c.u s) * h₂

/-- Exact reduction of the two measured entries. In particular the active response is real. -/
theorem matrix_entries (hs : 0 < s) (hy : 0 ≤ y) :
    c.matrixResponse s y = (c.response s y : ℂ) ∧ c.matrixAmp s y = c.amp s y := by
  obtain ⟨ha, hb⟩ := c.reduced_solution hs hy
  refine ⟨?_, hb⟩
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [c.response_of_R hs, ha, response]
  push_cast
  rw [← mul_div_assoc, mul_div_mul_left _ _ hn]

/-- One measured modulus has exactly the two stated possibilities. -/
theorem matrix_modulus_iff (hs : 0 < s) (hg : c.g s ≠ 0) (hy : 0 < y) (hz : 0 < z) :
    ‖c.matrixAmp s z‖ = ‖c.matrixAmp s y‖ ↔ z = y ∨ z = c.dual s y := by
  rw [(c.matrix_entries hs hz.le).2, (c.matrix_entries hs hy.le).2]
  exact c.amp_norm_eq_iff hs hg hy hz

/-- Two distinct transfer moduli recover the coupling of the original matrix. -/
theorem recover_matrix (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t)
    (hgs : c.g s ≠ 0) (hgt : c.g t ≠ 0) (hy : 0 < y) :
    c.recover s t ‖c.matrixAmp s y‖ ‖c.matrixAmp t y‖ = y := by
  rw [(c.matrix_entries hs hy.le).2, (c.matrix_entries ht hy.le).2]
  exact c.recover_amp hs ht hst hgs hgt hy

/-- Multiplication of the active direction by a common unit complex scalar
does not change any modulus of the original matrix amplitude. -/
theorem phase_invariance (d : GHUX.Channel ι) (p : ℂ) (hp : ‖p‖ = 1)
    (hb : d.b = c.b) (hv : ∀ i, d.v i = p * c.v i) (hs : 0 < s) (hy : 0 ≤ y) :
    ‖d.matrixAmp s y‖ = ‖c.matrixAmp s y‖ := by
  have hu : d.u s = c.u s := by
    simp only [u, hb, hv, Complex.norm_mul, hp, one_mul]
  have hg : d.g s = p ^ 2 * c.g s := by
    unfold g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb, hv, mul_pow, mul_left_comm]
  have hnorm : ‖d.g s‖ = ‖c.g s‖ := by
    rw [hg, Complex.norm_mul, Complex.norm_pow, hp, one_pow, one_mul]
  have hk : d.k s = c.k s := by rw [k, k, hu, hnorm]
  rw [(d.matrix_entries hs hy).2, (c.matrix_entries hs hy).2,
    d.amp_norm hs hy, c.amp_norm hs hy, den, den, hu, hk, hnorm]

end GHUX.Channel
