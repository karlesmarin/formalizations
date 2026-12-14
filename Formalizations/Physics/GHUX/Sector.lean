/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination

/-!
# Open half-plane, inversion and compression

For a complex diagonal in an open half-plane and a Hermitian matrix T, the positivity of the
rotated real part of K and of its inverse is proved. From this the equality of kernels of the
compressed block follows. The result admits complex response matrices F if one compresses with
the adjoint.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Sector
open Matrix
open scoped ComplexConjugate

variable {S E I : Type*} [Fintype S] [Fintype E] [Fintype I]
variable {p : ℂ} {b : S → ℂ} {A T : Matrix S S ℂ} {F : Matrix S E ℂ}

def Positive (p : ℂ) (b : S → ℂ) := ∀ j, 0 < (p*b j).re
def HalfPlane (b : S → ℂ) := ∃ p : ℂ, Positive p b

def form (p : ℂ) (A : Matrix S S ℂ) (v : S → ℂ) :=
  (p * (star v ⬝ᵥ (A *ᵥ v))).re

def Accretive (p : ℂ) (A : Matrix S S ℂ) := ∀ v, v ≠ 0 → 0 < form p A v

theorem form_zero (p : ℂ) (A : Matrix S S ℂ) : form p A 0 = 0 := by simp [form]

theorem compression (p : ℂ) (A : Matrix S S ℂ) (F : Matrix S E ℂ) (v : E → ℂ) :
    form p (Fᴴ*A*F) v = form p A (F *ᵥ v) := by
  rw [form,form,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec]

namespace Accretive

theorem strict (h : Accretive p A) {v : S → ℂ} (hv : v ≠ 0) : 0 < form p A v := h _ hv

theorem nonneg (h : Accretive p A) (v : S → ℂ) : 0 ≤ form p A v := by
  by_cases hv : v = 0
  · rw [hv,form_zero]
  exact (h v hv).le

theorem detects (h : Accretive p A) (v : S → ℂ) : form p A v = 0 ↔ v = 0 :=
  ⟨fun hz => by_contra fun hn => (h v hn).ne' hz,fun hv => by rw [hv,form_zero]⟩

theorem kernel (h : Accretive p A) (F : Matrix S E ℂ) (v : E → ℂ) :
    (Fᴴ*A*F) *ᵥ v = 0 ↔ F *ᵥ v = 0 := by
  constructor
  · intro he
    rw [← h.detects,← compression]
    simp [form,he]
  · intro hv
    rw [← mulVec_mulVec,hv,mulVec_zero]

theorem pullback (h : Accretive p A) (hf : ∀ v, F *ᵥ v = 0 → v = 0) :
    Accretive p (Fᴴ*A*F) := by
  intro v hv
  rw [compression]
  exact h _ (fun he => hv (hf _ he))

variable [DecidableEq S]

theorem nonsingular (h : Accretive p A) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero,Ne,← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v,hv,he⟩
  exact hv ((h.detects v).mp (by simp [form,he]))

theorem inverse (h : Accretive p A) : Accretive (conj p) A⁻¹ := by
  intro v hv
  let u := A⁻¹ *ᵥ v
  have he : A *ᵥ u = v := by
    rw [show u = _ from rfl,mulVec_mulVec,mul_nonsing_inv _ h.nonsingular,one_mulVec]
  have hu : u ≠ 0 := by
    intro hz
    exact hv (by rw [← he,hz,mulVec_zero])
  have hh := h u hu
  rw [form,he] at hh
  change 0 < (conj p * (star v ⬝ᵥ u)).re
  rw [star_dotProduct]
  change 0 < (conj p * conj (star u ⬝ᵥ v)).re
  rw [← map_mul,Complex.conj_re]
  exact hh

end Accretive

namespace Positive

omit [Fintype S] in
theorem ne (h : Positive p b) (j : S) : b j ≠ 0 := by
  intro hz
  have hh := h j
  simp [hz] at hh

omit [Fintype S] in
theorem reciprocal (h : Positive p b) : Positive p (fun j => (conj (b j))⁻¹) := by
  intro i
  have hn := Complex.normSq_pos.mpr (h.ne i)
  have he : p * (conj (b i))⁻¹ = (p*b i)/(Complex.normSq (b i):ℂ) := by
    rw [← Complex.mul_conj]
    have hz := h.ne i
    have hc : conj (b i) ≠ 0 := by simpa using hz
    field_simp
  rw [he,Complex.div_ofReal_re]
  exact div_pos (h i) hn

end Positive

variable [DecidableEq S]

theorem diagonal_form (p : ℂ) (b v : S → ℂ) :
    form p (diagonal b) v = ∑ i, (p*b i).re * Complex.normSq (v i) := by
  rw [form,dotProduct,Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply,mulVec_diagonal]
  change (p * (conj (v i) * (b i*v i))).re = _
  rw [show p*(conj (v i)*(b i*v i)) = p*b i*(v i*conj (v i)) by ring,
    Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

namespace Positive

theorem diag (h : Positive p b) : Accretive p (diagonal b) := by
  intro v hv
  rw [diagonal_form]
  apply Finset.sum_pos'
  · exact fun i _ => mul_nonneg (h i).le (Complex.normSq_nonneg _)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact ⟨i,Finset.mem_univ _,mul_pos (h i) (Complex.normSq_pos.mpr hi)⟩

end Positive

def core (b : S → ℂ) (T : Matrix S S ℂ) :=
  diagonal (fun i => (conj (b i))⁻¹) + T * diagonal b * T

theorem core_positive (h : Positive p b) (ht : Tᴴ = T) : Accretive p (core b T) := by
  intro v hv
  have ha := h.reciprocal.diag v hv
  have hb := h.diag.nonneg (T *ᵥ v)
  rw [← compression,ht] at hb
  rw [core,form,add_mulVec,dotProduct_add,mul_add,Complex.add_re]
  exact add_pos_of_pos_of_nonneg ha hb

def response (F : Matrix S E ℂ) (b : S → ℂ) (T : Matrix S S ℂ) :=
  Fᴴ * (core b T)⁻¹ * F

theorem sector_kernel (h : Positive p b) (ht : Tᴴ = T) (F : Matrix S E ℂ) (v : E → ℂ) :
    response F b T *ᵥ v = 0 ↔ F *ᵥ v = 0 :=
  (core_positive h ht).inverse.kernel F v

end GHUX.Sector
