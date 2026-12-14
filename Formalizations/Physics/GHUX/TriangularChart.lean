/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.GraphSpectrum
public import Formalizations.Physics.GHUX.Horn

/-!
# Regular charts in dimension three

A triangularization by two unitaries is transported to a regular chart of the boundary kernel. For
three distinct entries three independent eigenforms are written. For a double entry a scalar block
and a triangular block of order two are used.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

open scoped ComplexOrder

variable {l : Bool} {r : Fin 3 → ℝ} {a b c u v w : ℂ}

def Allowed (l : Bool) (a : ℂ) := ∃ i, slope l i = a

theorem allowed_ne (h : Allowed l a) : a ≠ 0 := by
  obtain ⟨i,rfl⟩ := h
  exact slope_ne l i

private theorem diag_tri (a b c : ℂ) :
    diagonal ![a,b,c] = tri a b c 0 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tri]

theorem origin_gram (hr : ∀ i, 0 < r i) :
    let E := origin (Real.sqrt (r 0)) (Real.sqrt (r 1)) (Real.sqrt (r 2))
    Eᴴ * E = realDiag r := by
  have he : origin (Real.sqrt (r 0)) (Real.sqrt (r 1)) (Real.sqrt (r 2)) =
      roots r := by
    rw [origin,← diag_tri,roots,realDiag]
    congr 1
    funext i
    fin_cases i <;> rfl
  dsimp only
  rw [he,roots_adj,roots,realDiag,diagonal_mul_diagonal,realDiag]
  congr 1
  funext i
  rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (hr i).le]

private theorem transport (hr : ∀ i, 0 < r i)
    (ha : Allowed l a) (hb : Allowed l b) (hc : Allowed l c)
    {T : M3} (h : Form (Real.sqrt (r 0)) (Real.sqrt (r 1)) (Real.sqrt (r 2)) T)
    {D : M3} (hd : D.det ≠ 0) (he : D * T = tri a b c 0 0 0 * D) :
    ∃ k, Chart l k r := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  obtain ⟨m,rfl⟩ := hc
  obtain ⟨P,Q,hp,hq,ht⟩ := h
  let E := origin (Real.sqrt (r 0)) (Real.sqrt (r 1)) (Real.sqrt (r 2))
  have hg : Eᴴ*E = realDiag r := origin_gram hr
  have hh : diagonal (slope l ∘ ![i,j,m]) =
      tri (slope l i) (slope l j) (slope l m) 0 0 0 := by
    rw [← diag_tri]
    congr 1
    funext y
    fin_cases y <;> rfl
  refine ⟨![i,j,m], Q * (P*E),D * Qᴴ,?_,?_,?_⟩
  · rw [det_mul,det_conjTranspose,Complex.star_def]
    exact mul_ne_zero hd (by simpa using det_ne_zero_of_left_inverse hq)
  · rw [hh,Matrix.mul_assoc,← Matrix.mul_assoc Qᴴ,hq,Matrix.one_mul]
    have hx := congrArg (fun M => M*Qᴴ) he
    rw [← ht] at hx
    simp only [Matrix.mul_assoc,mul_eq_one_comm.mp hq,Matrix.mul_one] at hx
    exact hx
  · rw [← Matrix.mul_assoc Q P E,conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (Q * P)ᴴ (Q * P),orth_comp hq hp,Matrix.mul_one,hg]

theorem three_different (hr : ∀ i, 0 < r i)
    (ha : Allowed l a) (hb : Allowed l b) (hc : Allowed l c)
    (h1 : r 2 ≤ ‖a‖^2 ∧ ‖a‖^2 ≤ r 0)
    (h2 : r 2 ≤ ‖b‖^2 ∧ ‖b‖^2 ≤ r 0)
    (h3 : r 2 ≤ ‖c‖^2 ∧ ‖c‖^2 ≤ r 0)
    (hp : ‖a‖^2 * ‖b‖^2 * ‖c‖^2 = r 0 * r 1 * r 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ∃ k, Chart l k r := by
  obtain ⟨z,f,g,hh⟩ := triangle (Real.sqrt_pos.mpr (hr 0))
    (Real.sqrt_pos.mpr (hr 1)) (Real.sqrt_pos.mpr (hr 2))
    (allowed_ne ha) (allowed_ne hb) (c := c)
    (by simpa only [Real.sq_sqrt (hr _).le] using h1)
    (by simpa only [Real.sq_sqrt (hr _).le] using h2)
    (by simpa only [Real.sq_sqrt (hr _).le] using h3)
    (by simpa only [Real.sq_sqrt (hr _).le] using hp)
  let D := tri ((a-b)*(a-c)) (b-c) 1 (z*(a-c)) (f*(a-b)+z*g) g
  have hd : D.det ≠ 0 := by
    simp [D,tri,det_fin_three,sub_ne_zero.mpr hab,sub_ne_zero.mpr hac,sub_ne_zero.mpr hbc]
  apply transport hr ha hb hc hh hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,tri,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem two_equal (hr : ∀ i, 0 < r i) (ha : Allowed l a) (hb : Allowed l b)
    (h1 : r 2 ≤ ‖a‖^2 ∧ ‖a‖^2 ≤ r 0) (hm : ‖a‖^2 = r 1)
    (hp : ‖a‖^2 * ‖b‖^2 = r 0 * r 2) (hab : a ≠ b) : ∃ k, Chart l k r := by
  obtain ⟨z,hh⟩ := repeated_triangle (Real.sqrt_pos.mpr (hr 0))
    (Real.sqrt_pos.mpr (hr 1)) (Real.sqrt_pos.mpr (hr 2))
    (allowed_ne ha) (b := b)
    (by simpa only [Real.sq_sqrt (hr _).le] using h1)
    (by simpa only [Real.sq_sqrt (hr _).le] using hm)
    (by simpa only [Real.sq_sqrt (hr _).le] using hp)
  let D := tri (a-b) 1 1 z 0 0
  have hd : D.det ≠ 0 := by simp [D,tri,det_fin_three,sub_ne_zero.mpr hab]
  apply transport hr ha hb ha hh hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,tri,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem three_equal (ha : Allowed l a) (he : ∀ i, r i = ‖a‖^2) :
    ∃ k, Chart l k r := by
  obtain ⟨j,rfl⟩ := ha
  refine ⟨fun _ => j,diagonal (fun _ => slope l j),1,?_,?_,?_⟩
  · rw [det_one]
    exact one_ne_zero
  · rw [Matrix.one_mul,Matrix.mul_one]
    rfl
  · rw [diagonal_conjTranspose,diagonal_mul_diagonal,realDiag]
    congr 1
    funext i
    rw [he,square_abs,mul_comm]
    rfl

end GHUX.Boundary
