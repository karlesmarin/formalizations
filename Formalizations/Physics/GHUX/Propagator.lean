/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Minors
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# From the physical propagator to the signed minors

For positive transfer it is proved that the doubled matrix of the model has determinant equal to
the denominator and that the first block of its inverse is the propagator. In the finite-size
complex bipartite model, reordering copies gives the minor formula and the specialization to
saturated support. The crossed block is arbitrary. Ordinary transposes are used in the square and
conjugates in the definition of the propagator.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Propagator
open Matrix Finset GHUX.Minors
open scoped ComplexOrder ComplexConjugate

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]

def shift (x : ℝ) : ℂ := Complex.I * (Real.sqrt x : ℂ)

def gram (M : Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  (x : ℂ) • (1 : Matrix ι ι ℂ) + Mᴴ * M

def amplitude (M : Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  (gram M x)⁻¹ * Mᴴ

def pair (M : Matrix ι ι ℂ) (x : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks M (shift x • 1) (shift x • 1) Mᴴ

theorem gram_unit (M : Matrix ι ι ℂ) {x : ℝ} (hx : 0 < x) : IsUnit (gram M x).det := by
  have hp : (0 : ℂ) < x := by exact_mod_cast hx
  apply (isUnit_iff_isUnit_det _).mp
  exact ((Matrix.PosDef.one.smul hp).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self M)).isUnit

private theorem shift_sq {x : ℝ} (hx : 0 < x) : shift x * shift x = -(x : ℂ) := by
  rw [← sq, shift, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hx.le, neg_one_mul]

theorem pair_det (M : Matrix ι ι ℂ) {x : ℝ} (hx : 0 < x) :
    (pair M x).det = (gram M x).det := by
  let Z := (shift x • (1 : Matrix ι ι ℂ))
  have hz : Z.det ≠ 0 := by
    simp [Z, shift, Complex.I_ne_zero, Real.sqrt_ne_zero'.mpr hx]
  have hs : Z * Z = -((x : ℂ) • (1 : Matrix ι ι ℂ)) := by
    rw [show Z = _ from rfl, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, shift_sq hx, neg_smul]
  have hc : M * Z = Z * M := by simp [Z]
  have he : fromBlocks (0 : Matrix ι ι ℂ) 1 1 (0 : Matrix ι ι ℂ) *
      (pair M x * fromBlocks Z 0 (-M) 1) = fromBlocks (-(gram M x)) Mᴴ 0 Z := by
    change fromBlocks _ _ _ _ * (fromBlocks M Z Z Mᴴ * _) = _
    simp only [fromBlocks_multiply, Matrix.mul_neg, hc, hs, gram, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_neg_cancel, zero_add, add_zero,
      neg_add]
  have hd := congrArg Matrix.det he
  rw [det_mul, det_swap, det_mul, det_fromBlocks_zero₁₂, det_one, mul_one,
    det_fromBlocks_zero₂₁, det_neg, mul_assoc] at hd
  exact mul_right_cancel₀ hz (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hd)

theorem pair_amplitude (M : Matrix ι ι ℂ) {x : ℝ} (hx : 0 < x) :
    (pair M x)⁻¹.toBlocks₁₁ = amplitude M x := by
  let N := (gram M x)⁻¹
  let Z := (shift x • (1 : Matrix ι ι ℂ))
  let T := fromBlocks (N * Mᴴ) (N * -Z) (0 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)
  have hc : Mᴴ * Z = Z * Mᴴ := by simp [Z]
  have hs : Z * Z = -((x : ℂ) • (1 : Matrix ι ι ℂ)) := by
    simp [Z, smul_smul, shift_sq hx]
  have he : T * pair M x =
      fromBlocks (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ) 0 (0 : Matrix ι ι ℂ) := by
    change fromBlocks _ _ _ _ * fromBlocks M Z Z Mᴴ = _
    have hi : N * ((x : ℂ) • (1 : Matrix ι ι ℂ) + Mᴴ * M) = 1 :=
      nonsing_inv_mul _ (gram_unit M hx)
    simp only [fromBlocks_multiply, Matrix.mul_assoc, hs, hc, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, add_neg_cancel, Matrix.zero_mul, zero_add]
    rw [add_comm, ← Matrix.mul_add, hi]
  have hu : IsUnit (pair M x).det := by rw [pair_det M hx]; exact gram_unit M hx
  have ht := congrArg (fun A => A * (pair M x)⁻¹) he
  rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one] at ht
  have hp := congrArg Matrix.toBlocks₁₁ ht
  have hr (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
      (fromBlocks (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ) 0 (0 : Matrix ι ι ℂ) * A).toBlocks₁₁ =
        A.toBlocks₁₁ := by
    conv_lhs => rw [← fromBlocks_toBlocks A, fromBlocks_multiply]
    simp
  rw [hr] at hp
  exact hp.symm

/-- Bipartite mass matrix. The two diagonal entries can be complex. -/
def mass (D : Matrix ι κ ℂ) (p : ι → ℂ) (r : κ → ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  fromBlocks (diagonal p) D Dᵀ (diagonal r)

def crossing (D : Matrix ι κ ℂ) (x : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  fromBlocks (shift x • 1) D Dᴴ (shift x • 1)

def source (p : ι → ℂ) (r : κ → ℂ) : ι ⊕ κ → ℂ := Sum.elim p (star r)

def exchange (ι κ : Type*) : ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ≃ ((ι ⊕ κ) ⊕ (ι ⊕ κ)) where
  toFun := fun
    | .inl (.inr i) => .inr (.inr i)
    | .inr (.inr i) => .inl (.inr i)
    | a => a
  invFun := fun
    | .inl (.inr i) => .inr (.inr i)
    | .inr (.inr i) => .inl (.inr i)
    | a => a
  left_inv := by rintro ((i | i) | (i | i)) <;> rfl
  right_inv := by rintro ((i | i) | (i | i)) <;> rfl

omit [Fintype ι] [Fintype κ] in
private theorem exchange_pair (D : Matrix ι κ ℂ) (p : ι → ℂ) (r : κ → ℂ) (x : ℝ) :
    (pair (mass D p r) x).submatrix (exchange ι κ) (exchange ι κ) =
      doubled (crossing D x) (source p r) (star (source p r)) := by
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [pair, mass, crossing, doubled, source, exchange, diagonal_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply] <;> split_ifs with h g <;> simp_all

def physical (D : Matrix ι κ ℂ) (p : ι → ℂ) (r : κ → ℂ) (E : Finset ι) (x : ℝ) : ℂ :=
  (port (amplitude (mass D p r) x) E).det

def denominator (D : Matrix ι κ ℂ) (p : ι → ℂ) (r : κ → ℂ) (x : ℝ) : ℂ :=
  (gram (mass D p r) x).det

theorem doubled_det (D : Matrix ι κ ℂ) (p : ι → ℂ) (r : κ → ℂ) {x : ℝ} (hx : 0 < x) :
    (doubled (crossing D x) (source p r) (star (source p r))).det = denominator D p r x := by
  rw [← exchange_pair, det_submatrix_equiv_self, pair_det _ hx, denominator]

/-- The active entries are unchanged by the permutation used in the determinant formula. -/
theorem doubled_entry (D : Matrix ι κ ℂ) (p : ι → ℂ) (r : κ → ℂ)
    {x : ℝ} (hx : 0 < x) (i j : ι) :
    (doubled (crossing D x) (source p r) (star (source p r)))⁻¹
        (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) =
      amplitude (mass D p r) x (Sum.inl i) (Sum.inl j) := by
  rw [← exchange_pair, inv_submatrix_equiv, ← pair_amplitude _ hx]
  rfl

theorem doubled_active (D : Matrix ι κ ℂ) (p : ι → ℂ) (r : κ → ℂ) (E : Finset ι)
    {x : ℝ} (hx : 0 < x) :
    (port (doubled (crossing D x) (source p r) (star (source p r)))⁻¹
        (E.disjSum (∅ : Finset κ))).det = physical D p r E x := by
  let e := firstCopy E κ
  rw [← exchange_pair, inv_submatrix_equiv, ← det_submatrix_equiv_self e,
    physical, ← pair_amplitude _ hx]
  rfl

/-- Indexing hypotheses on E and S. -/
def sites (p : ι → ℂ) (r : κ → ℂ) (E : Finset ι) (S : Finset (ι ⊕ κ)) : Prop :=
  Disjoint (E.disjSum (∅ : Finset κ)) S ∧ ∀ i, i ∈ S ↔ source p r i ≠ 0

def coefficient (p : ι → ℂ) (r : κ → ℂ) (S : Finset (ι ⊕ κ)) : ℂ :=
  (-1) ^ (Fintype.card (ι ⊕ κ) - S.card) * (∏ j ∈ S, star (source p r) j)

def conservedMinor (D : Matrix ι κ ℂ) (E : Finset ι) (S : Finset (ι ⊕ κ)) (x : ℝ) : ℂ :=
  minor (crossing D x) (E.disjSum (∅ : Finset κ)) S

variable {p : ι → ℂ} {r : κ → ℂ} {E : Finset ι} {S : Finset (ι ⊕ κ)}

omit [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] in
private theorem unsupported (hs : sites p r E S) :
    (∀ i ∉ S, source p r i = 0) ∧ (∀ i ∉ S, star (source p r) i = 0) := by
  have h : ∀ i ∉ S, source p r i = 0 :=
    fun i hi => not_ne_iff.mp (mt (hs.2 i).mpr hi)
  exact ⟨h, fun i hi => by rw [Pi.star_apply, h i hi, star_zero]⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem coefficient_nonzero (hs : sites p r E S) : coefficient p r S ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact Finset.prod_ne_zero_iff.mpr fun i hi => by
    rw [Pi.star_apply, Ne, star_eq_zero]
    exact (hs.2 i).mp hi

private theorem doubled_unit (D : Matrix ι κ ℂ) (p : ι → ℂ) (r : κ → ℂ)
    {x : ℝ} (hx : 0 < x) :
    IsUnit (doubled (crossing D x) (source p r) (star (source p r))).det := by
  rw [doubled_det D p r hx]
  exact gram_unit _ hx

/-- Full signed expansion for all finite channel and source sets. -/
theorem signed_identity (D : Matrix ι κ ℂ) {x : ℝ} (hx : 0 < x) (hs : sites p r E S) :
    denominator D p r x * physical D p r E x =
      expansion (crossing D x) (source p r) (star (source p r)) (E.disjSum ∅) S := by
  rw [← doubled_det D p r hx, ← doubled_active D p r E hx]
  exact signed_minors _ _ _ _ _ hs.1 (unsupported hs).1 (unsupported hs).2
    (doubled_unit D p r hx)

theorem port_excess (D : Matrix ι κ ℂ) {x : ℝ} (hx : 0 < x) (hs : sites p r E S)
    (hlt : S.card < E.card) : physical D p r E x = 0 := by
  rw [← doubled_active D p r E hx]
  exact too_many_ports _ _ _ _ _ hs.1 (unsupported hs).1 (unsupported hs).2
    (doubled_unit D p r hx) (by simpa using hlt)

theorem port_saturation (D : Matrix ι κ ℂ) {x : ℝ} (hx : 0 < x) (hs : sites p r E S)
    (heq : E.card = S.card) :
    denominator D p r x * physical D p r E x =
      coefficient p r S * conservedMinor D E S x ^ 2 := by
  rw [← doubled_det D p r hx, ← doubled_active D p r E hx]
  exact saturated _ _ _ _ _ hs.1 (unsupported hs).1 (unsupported hs).2
    (doubled_unit D p r hx) (by simpa using heq)

theorem unchanged_zeros (D : Matrix ι κ ℂ) {x : ℝ} (hx : 0 < x) (hs : sites p r E S)
    (heq : E.card = S.card) : physical D p r E x = 0 ↔ conservedMinor D E S x = 0 := by
  have hu : denominator D p r x ≠ 0 := (gram_unit _ hx).ne_zero
  have hz : denominator D p r x * physical D p r E x = 0 ↔
      coefficient p r S * conservedMinor D E S x ^ 2 = 0 := by rw [port_saturation D hx hs heq]
  simpa [hu, coefficient_nonzero hs] using hz

end GHUX.Propagator
