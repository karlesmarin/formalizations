/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Endpoints

/-!
# Singular realization with three local rows

For x interior between 0 and 1 the three orthonormal vectors and the three familiar rows
corresponding to the spectrum (0,x,1) are given. The vanishing of the quadratic polynomial at the
three distinct slopes is deduced by differences without presupposing the independence of the rows.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

open scoped ComplexOrder

variable {l : Bool} {a b : ℂ}

def branch : Fin 3 → Fin 4 := ![0,1,2]

private theorem separate_slopes (l : Bool) :
    let d := slope l ∘ branch
    d 0 ≠ d 1 ∧ d 0 ≠ d 2 ∧ d 1 ≠ d 2 := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by positivity
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by positivity
  cases l
  · have hh : ∀ {x y : ℂ}, x ≠ y → (Real.sqrt 3:ℂ)*x ≠ (Real.sqrt 3:ℂ)*y :=
      fun h he => h (mul_left_cancel₀ h3 he)
    exact ⟨hh (by norm_num : (1:ℂ) ≠ -1/3),hh (by norm_num : (1:ℂ) ≠ -1),
      hh (by norm_num : (-1:ℂ)/3 ≠ -1)⟩
  · have hh : ∀ {x y : ℂ}, x ≠ y → (Real.sqrt 2:ℂ)*x ≠ (Real.sqrt 2:ℂ)*y :=
      fun h he => h (mul_left_cancel₀ h2 he)
    exact ⟨hh (by norm_num : (1:ℂ) ≠ -1/2),hh (by norm_num : (1:ℂ) ≠ -2),
      hh (by norm_num : (-1:ℂ)/2 ≠ -2)⟩

private theorem quadratic {u v w s t p : ℂ}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : s + t*u = p*u^2) (hv : s + t*v = p*v^2) (hw : s + t*w = p*w^2) :
    s = 0 ∧ t = 0 ∧ p = 0 := by
  have h1 : t = p*(u+v) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr huv)
    linear_combination hu - hv
  have h2 : t = p*(u+w) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr huw)
    linear_combination hu - hw
  have h3 : p = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hvw)
    linear_combination h2 - h1
  subst p
  simp at h1
  simp [h1] at hu
  exact ⟨hu,h1,rfl⟩

def upper (a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0,a,0; 0,0,0; 0,0,1]
def lower (b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0,0,0; 0,b,0; 1,0,0]
def rows (l : Bool) (a b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => ![b,a*slope l (branch i),0] j

private theorem read_rows (l : Bool) (a b : ℂ) (z : Fin 3 → ℂ) (i : Fin 3) :
    (rows l a b *ᵥ z) i = b*z 0 + a*slope l (branch i)*z 1 := by
  simp [rows,mulVec,dotProduct,Fin.sum_univ_succ]

private theorem exact_rows (l : Bool) (ha : a ≠ 0) (hb : b ≠ 0) (x y : Fin 3 → ℂ) :
    (∃ z, upper a *ᵥ z = x ∧ lower b *ᵥ z = y) ↔
      rows l a b *ᵥ y = diagonal (slope l ∘ branch) *ᵥ (rows l a b *ᵥ x) := by
  constructor
  · rintro ⟨z,rfl,rfl⟩
    funext i
    rw [mulVec_diagonal,read_rows,read_rows,Function.comp_apply]
    simp [lower,upper,mulVec,dotProduct,Fin.sum_univ_succ]
    ring
  · intro he
    let d := slope l ∘ branch
    have hh (i : Fin 3) : b*y 0 + (a*y 1-b*x 0)*d i = a*x 1*(d i)^2 := by
      have hi := congrFun he i
      rw [mulVec_diagonal,read_rows,read_rows,Function.comp_apply] at hi
      dsimp [d]
      linear_combination hi
    obtain ⟨hu,hv,hw⟩ := separate_slopes l
    obtain ⟨hy,hz,hx⟩ := quadratic hu hv hw (hh 0) (hh 1) (hh 2)
    have h0 := (mul_eq_zero.mp hy).resolve_left hb
    have h1 := (mul_eq_zero.mp hx).resolve_left ha
    have ht : b*(x 0/a) = y 1 := by
      rw [← mul_div_assoc,div_eq_iff ha,mul_comm (y 1)]
      exact (sub_eq_zero.mp hz).symm
    refine ⟨![y 2,x 0/a,x 2],?_,?_⟩ <;> funext i <;> fin_cases i <;>
      simp [upper,lower,mulVec,dotProduct,Fin.sum_univ_succ,h0,h1,ht]
    field_simp

theorem realize_endpoints (l : Bool) {x : Fin 3 → ℝ} (h : Endpoints x) : Realized l x := by
  let a := Real.sqrt (x 1)
  let b := Real.sqrt (1-x 1)
  obtain ⟨hl,ha,hb,hr⟩ := h
  have ha0 : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  have hb0 : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (sub_pos.mpr hb)).ne'
  have ha2 : (a:ℂ)*a = x 1 := by rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt ha.le]
  have hb2 : (b:ℂ)*b = 1-(x 1:ℂ) := by
    rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (sub_nonneg.mpr hb.le),
      Complex.ofReal_sub,Complex.ofReal_one]
  refine ⟨branch,upper a,lower b,rows l a b,⟨?_,exact_rows l ha0 hb0⟩,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper,lower,Matrix.mul_apply,Fin.sum_univ_succ,ha2,hb2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper,realDiag,Matrix.mul_apply,Fin.sum_univ_succ,hl,hr,ha2]

end GHUX.Boundary
