/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Tactic.Ring

/-!
# Kernel of the integrated response and phase remainder

Proves the intersection of kernels by means of a nonnegative real functional and a finite number
of points of the support. The interpolation admits complex coefficients. The equivalence with the
moments uses Vandermonde and the evaluation of the numerator at the poles. The sector detection
and the spectral decomposition of the network are justified in the paper. The equality case in the
phase obstruction for two contributions is also checked.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open MeasureTheory

namespace GHUX.Integrated

variable {X E V W K I J : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Zero W]
    [CommRing K] [IsDomain K] [Fintype I] {μ : Measure X}

/-- A nonnegative continuous observation of a zero integral vanishes on the support. -/
theorem zero_on_support {a : X → E} (ha : Integrable a μ) (L : E →L[ℝ] ℝ)
    (hc : Continuous (fun x => L (a x))) (hn : ∀ x, 0 ≤ L (a x))
    (h : (∫ x, a x ∂μ) = 0) {x : X} (hx : x ∈ μ.support) : L (a x) = 0 := by
  have hz : (∫ y, L (a y) ∂μ) = 0 := by
    rw [L.integral_comp_comm ha, h, map_zero]
  have hae : (fun y => L (a y)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hn (L.integrable_comp ha)).mp hz
  have hclosed : IsClosed {y | L (a y) = 0} := isClosed_eq hc continuous_const
  have hnull : μ {y | L (a y) = 0}ᶜ = 0 := ae_iff.mp hae
  rw [Measure.support_eq_sInter] at hx
  exact Set.mem_sInter.mp hx _ ⟨hclosed, hnull⟩

/-- At fixed input z, L reads the real part of the rotated scalar response.
The coordinates of F can be cleared independently before interpolation. -/
theorem integrated_kernel
    {A : X → V →L[ℝ] E} (ha : Integrable A μ)
    (F : X → V → W) (z : V) (L : E →L[ℝ] ℝ)
    (hc : Continuous (fun x => L (A x z))) (hn : ∀ x, 0 ≤ L (A x z))
    (detect : ∀ x, L (A x z) = 0 ↔ F x z = 0)
    (back : ∀ x, F x z = 0 → A x z = 0)
    (coord : X → K) (pt : I → X) (inside : ∀ i, pt i ∈ μ.support)
    (distinct : Function.Injective (fun i => coord (pt i)))
    (p : J → Polynomial K) (degree : ∀ j, (p j).natDegree < Fintype.card I)
    (cleared : ∀ x, F x z = 0 ↔ ∀ j, (p j).eval (coord x) = 0) :
    (∫ x, A x ∂μ) z = 0 ↔ ∀ x, F x z = 0 := by
  rw [ContinuousLinearMap.integral_apply ha]
  constructor
  · intro h
    have hz : ∀ i, F (pt i) z = 0 := fun i =>
      (detect (pt i)).mp (zero_on_support (a := fun x => A x z)
        ((ContinuousLinearMap.apply ℝ E z).integrable_comp ha) L hc hn h (inside i))
    have pp : ∀ j, p j = 0 := fun j =>
      (p j).eq_zero_of_natDegree_lt_card_of_eval_eq_zero distinct
        (fun i => (cleared (pt i)).mp (hz i) j) (degree j)
    intro x
    exact (cleared x).mpr fun j => by rw [pp j, Polynomial.eval_zero]
  · intro hf
    have hzero : (fun x => A x z) = fun _ => (0 : E) := funext fun x => back x (hf x)
    rw [hzero, integral_zero]

/-- In a spectral decomposition the residues are the components of C Pᵢ J_E z.
At each negative eigenvalue, the numerator equals the residue times a nonzero
factor. Under that hypothesis, n distinct evaluations detect the first n moments. -/
theorem samples_iff_moments {n : ℕ} (lam u v c : Fin n → K)
    (hl : Function.Injective lam) (hu : Function.Injective u)
    (hc : ∀ i, c i ≠ 0) (p : Polynomial K) (hp : p.natDegree < n)
    (residue : ∀ i, p.eval (-lam i) = v i * c i) :
    (∀ i, p.eval (u i) = 0) ↔
    (∀ k : Fin n, (∑ i, v i * lam i ^ (k : ℕ)) = 0) := by
  have hd : p.natDegree < Fintype.card (Fin n) := by simpa using hp
  constructor
  · intro hs
    have hz := p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hu hs hd
    have hv (i : Fin n) : v i = 0 := by
      have h := residue i
      rw [hz, Polynomial.eval_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_right (hc i)
    intro k
    simp [hv]
  · intro hm
    have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hl hm
    have hneg : Function.Injective (fun i => -lam i) := fun _ _ h => hl (neg_injective h)
    have hz : p = 0 := p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hneg
      (fun i => by simpa [hv] using residue i) hd
    intro i
    rw [hz, Polynomial.eval_zero]

/-- With s and c the sine and cosine of the half phase, the excess over the
squared lower bound vanishes for balanced moduli or vanishing cosine. -/
theorem phase_floor (a b s c : ℝ) (circle : s ^ 2 + c ^ 2 = 1) :
    (a + b) ^ 2 * s ^ 2 ≤ (a - b) ^ 2 + 4 * a * b * s ^ 2 ∧
    ((a - b) ^ 2 + 4 * a * b * s ^ 2 = (a + b) ^ 2 * s ^ 2 ↔ a = b ∨ c = 0) := by
  have rest : (a - b) ^ 2 + 4 * a * b * s ^ 2 - (a + b) ^ 2 * s ^ 2 =
      ((a - b) * c) ^ 2 := by
    calc
      _ = (a - b) ^ 2 * (1 - s ^ 2) := by ring
      _ = _ := by rw [show 1 - s ^ 2 = c ^ 2 from sub_eq_iff_eq_add.mpr
                         (by rw [add_comm, circle]), mul_pow]
  constructor
  · exact sub_nonneg.mp ((sq_nonneg ((a - b) * c)).trans rest.ge)
  · rw [← sub_eq_zero, rest]
    simp [sub_eq_zero]

end GHUX.Integrated
