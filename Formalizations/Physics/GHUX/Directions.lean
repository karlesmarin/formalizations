/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.LinearAlgebra.Matrix.Charpoly.Jacobi
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Two directions in the moments of the squared masses

Formalizes `th:direcciones` from the determinant comparison formula of the section. In the
variable T = -1/x the phase term is the convolution of the walks w, shifted by two degrees. The
common phase-free factor has constant term one. No identities are assumed for the traces; they
are deduced from the Jacobi formula published in
`Formalizations.LinearAlgebra.Matrix.Charpoly.Jacobi`. The proof works over complex matrices,
with the squared masses as the spectrum in the application of the paper.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open scoped ComplexConjugate PowerSeries
open PowerSeries Finset

namespace GHUX.Directions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable section

/-- Projection onto the product of two complex walks. -/
def project (z x y : ℂ) : ℝ := (z * conj (x*y)).re

/-- Coefficient of the difference of determinants normalized by the common factor. The index n+2
counts the two insertions. -/
def drive (w : ℕ → ℂ) (z : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | n+2 => -2 * (↑(∑ i ∈ range (n+1), project z (w i) (w (n-i))) : ℂ)

/-- Jacobi formula for two candidates with equal moduli, written as an identity of the reciprocal
characteristic series. -/
def Comparison (A B : Matrix ι ι ℂ) (w : ℕ → ℂ) (z : ℂ) : Prop :=
  ∃ R : ℂ⟦X⟧, constantCoeff R = 1 ∧
    (A.charpolyRev : ℂ⟦X⟧) - (B.charpolyRev : ℂ⟦X⟧) = R * mk (drive w z)

/-- Difference of moments of order k. -/
def diff (A B : Matrix ι ι ℂ) (k : ℕ) := (A ^ k).trace - (B ^ k).trace

variable {A B : Matrix ι ι ℂ} {w : ℕ → ℂ} {z : ℂ} {d e : ℕ}

private theorem first_product {R S : ℂ⟦X⟧} {n : ℕ} (h : ∀ i < n, coeff i S = 0) :
    coeff n (R*S) = constantCoeff R * coeff n S := by
  rw [coeff_mul,sum_eq_single_of_mem (0,n) (mem_antidiagonal.mpr (zero_add n))]
  · exact congrArg (· * coeff n S) (coeff_zero_eq_constantCoeff_apply R)
  · rintro ⟨i,j⟩ hij hn
    have H : i+j=n := mem_antidiagonal.mp hij
    have h₁ : j < n := by
      by_contra hf
      exact hn (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    exact mul_eq_zero_of_right _ (h j h₁)

private theorem determinant_lead (h : Comparison A B w z) {n : ℕ}
    (h₀ : ∀ i < n, drive w z i = 0) :
    coeff n ((A.charpolyRev : ℂ⟦X⟧)-(B.charpolyRev : ℂ⟦X⟧)) = drive w z n := by
  obtain ⟨R,hR,he⟩ := h
  rw [he,first_product (S:=mk (drive w z)) (by simpa only [coeff_mk] using h₀),
    hR,one_mul,coeff_mk]

private theorem diff_lead_succ (h : Comparison A B w z) (n : ℕ)
    (h₀ : ∀ i < n+1, drive w z i = 0) : diff A B (n+1) = -(n+1:ℂ)*drive w z (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let F : ℂ⟦X⟧ := A.charpolyRev
    let G : ℂ⟦X⟧ := B.charpolyRev
    let S : ℂ⟦X⟧ := mk fun i => (A^(i+1)).trace
    let T : ℂ⟦X⟧ := mk fun i => (B^(i+1)).trace
    have hA : d⁄dX F = -F*S := Matrix.derivative_coe_charpolyRev A
    have hB : d⁄dX G = -G*T := Matrix.derivative_coe_charpolyRev B
    have hfg : d⁄dX (F-G) = -(F*(S-T)) - T*(F-G) := by
      rw [map_sub,hA,hB]; ring
    have hm (i : ℕ) : coeff i (S-T) = diff A B (i+1) := by
      rw [map_sub]; unfold S T diff; rw [coeff_mk,coeff_mk]
    have hz (i : ℕ) (hi : i < n) : coeff i (S-T) = 0 := by
      rw [hm,ih i hi (by intro j hj; exact h₀ j (by omega)),h₀ _ (by omega),mul_zero]
    have hf (i : ℕ) (hi : i < n+1) : coeff i (F-G) = 0 :=
      (determinant_lead h (fun j hj => h₀ j (hj.trans hi))).trans (h₀ i hi)
    have hF : constantCoeff F = 1 := by
      unfold F
      rw [Polynomial.constantCoeff_coe,Polynomial.coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev]
    have H := congrArg (coeff n) hfg
    have hv : coeff (n+1) (F-G) = drive w z (n+1) := determinant_lead h h₀
    rw [coeff_derivative,hv,map_sub,map_neg,first_product hz,first_product (S:=F-G)
      (fun i hi => hf i (by omega)),hF,one_mul,hm,hf n (by omega),mul_zero,sub_zero] at H
    linear_combination H

/-- If no earlier coefficient of the determinant changes, the first variation of the trace is
minus the index times the normalized coefficient. -/
theorem first_trace (h : Comparison A B w z) (n : ℕ)
    (h₀ : ∀ i < n, drive w z i = 0) : diff A B n = -(n:ℂ)*drive w z n := by
  cases n with
  | zero => simp [diff]
  | succ n => simpa only [Nat.cast_add,Nat.cast_one] using diff_lead_succ h n h₀

private theorem early_equal (h : Comparison A B w z) {n : ℕ}
    (h₀ : ∀ i < n, drive w z i = 0) {i : ℕ} (hi : i < n) : diff A B i = 0 := by
  rw [first_trace h _ (fun j hj => h₀ _ (hj.trans hi)),h₀ _ hi,mul_zero]

/-- Primer recorrido no nulo. -/
def First (w : ℕ → ℂ) (d : ℕ) : Prop := w d ≠ 0 ∧ ∀ i < d, w i = 0

/-- First walk with orientation independent of the initial one. -/
def Second (w : ℕ → ℂ) (d e : ℕ) : Prop :=
  (w e * conj (w d)).im ≠ 0 ∧ ∀ i < e, (w i * conj (w d)).im = 0

private theorem early_first (hd : First w d) (z : ℂ) :
    ∀ i < 2*d+2, drive w z i = 0 := by
  rintro (_|(_|i)) hi
  · rfl
  · rfl
  rw [drive]
  suffices hh : (∑ j ∈ range (i+1), project z (w j) (w (i-j))) = 0 by rw [hh]; simp
  apply sum_eq_zero
  intro j hj
  by_cases h : j < d
  · simp [project,hd.2 j h]
  · have H : i-j < d := by omega
    simp [project,hd.2 _ H]

private theorem at_first (hd : First w d) (z : ℂ) :
    drive w z (2*d+2) = -2 * (project z (w d) (w d) : ℂ) := by
  rw [drive,sum_eq_single_of_mem d (mem_range.mpr (by omega))]
  · rw [show 2*d-d=d by omega]
  · intro j hj hne
    by_cases h : j < d
    · simp [project,hd.2 j h]
    · have h' : j ≤ 2*d := by have := mem_range.mp hj; omega
      have H : 2*d-j < d := by omega
      simp [project,hd.2 _ H]

private theorem real_multiple {q x : ℂ} (hq : q ≠ 0) (hx : (x*conj q).im = 0) :
    ∃ r : ℝ, x = (r:ℂ)*q := by
  have H : (x/q).im = 0 := by
    rw [Complex.div_im,← sub_div]
    rw [Complex.mul_im,Complex.conj_re,Complex.conj_im] at hx
    rw [show x.im*q.re-x.re*q.im = 0 by linarith only [hx],zero_div]
  refine ⟨(x/q).re,(div_eq_iff hq).mp ?_⟩
  apply Complex.ext <;> simp [H]

private theorem vanishing {q x y : ℂ} (hq : q ≠ 0) (hx : (x*conj q).im = 0)
    (hy : (y*conj q).im = 0) (hz : project z q q = 0) : project z x y = 0 := by
  obtain ⟨r,rfl⟩ := real_multiple hq hx
  obtain ⟨s,rfl⟩ := real_multiple hq hy
  unfold project at *
  rw [show z*conj (r*q*(s*q)) = (↑(r*s:ℝ):ℂ)*(z*conj (q*q)) by
    simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]; ring]
  rw [Complex.mul_re, hz,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]

private theorem second_later (hd : First w d) (he : Second w d e) : d < e := by
  rcases lt_trichotomy d e with h|rfl|h
  · exact h
  · exact (he.1 (by rw [Complex.mul_conj,Complex.ofReal_im])).elim
  · exact (he.1 (by rw [hd.2 e h,zero_mul,Complex.zero_im])).elim

private theorem early_second (hd : First w d) (he : Second w d e)
    (hz : project z (w d) (w d) = 0) : ∀ i < d+e+2, drive w z i = 0 := by
  rintro (_|(_|i)) hi
  · rfl
  · rfl
  rw [drive]
  suffices hh : (∑ j ∈ range (i+1), project z (w j) (w (i-j))) = 0 by rw [hh]; simp
  apply sum_eq_zero
  intro j hj
  have hj' := mem_range.mp hj
  by_cases h : j < d
  · simp [project,hd.2 j h]
  by_cases h' : i-j < d
  · simp [project,hd.2 _ h']
  exact vanishing hd.1 (he.2 _ (by omega)) (he.2 _ (by omega)) hz

private theorem at_second (hd : First w d) (he : Second w d e)
    (hz : project z (w d) (w d) = 0) :
    drive w z (d+e+2) = -4 * (project z (w d) (w e) : ℂ) := by
  have hde := second_later hd he
  let f (i : ℕ) := project z (w i) (w (d+e-i))
  have hs : ∑ i ∈ range (d+e+1), f i = f d + f e := by
    rw [← add_sum_erase _ _ (mem_range.mpr (by omega : d < d+e+1)),
      sum_eq_single_of_mem e (mem_erase.mpr ⟨hde.ne',mem_range.mpr (by omega)⟩)]
    intro j hj hj'
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hj
    have H := mem_range.mp h₂
    by_cases h : j < d
    · simp [f,project,hd.2 j h]
    by_cases h' : d+e-j < d
    · simp [f,project,hd.2 _ h']
    exact vanishing hd.1 (he.2 _ (by omega)) (he.2 _ (by omega)) hz
  have heq : f e = project z (w d) (w e) := by
    unfold f project
    rw [show d+e-e=d by omega,mul_comm (w e)]
  have heq' : f d = project z (w d) (w e) := by
    unfold f
    rw [show d+e-d=e by omega]
  change -2 * (↑(∑ i ∈ range (d+e+1),f i):ℂ) = _
  rw [hs,heq,heq',Complex.ofReal_add]
  ring

/-- T16. Up to order 2d+2 the only new phase information is a projection, with its exact numerical
factor. -/
theorem first_direction (h : Comparison A B w z) (hd : First w d) :
    (∀ i < 2*d+2, diff A B i = 0) ∧
    diff A B (2*d+2) = 2 * (↑(2*d+2 : ℕ):ℂ) * (project z (w d) (w d) : ℂ) := by
  refine ⟨fun _ hi => early_equal h (early_first hd z) hi,?_⟩
  rw [first_trace h _ (early_first hd z),at_first hd]
  ring

private theorem first_eq (h : Comparison A B w z) (hd : First w d)
    (h₁ : diff A B (2*d+2) = 0) : project z (w d) (w d) = 0 := by
  rw [(first_direction h hd).2] at h₁
  have hn : (↑(2*d+2 : ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (mul_ne_zero two_ne_zero hn))

/-- T16. Once the first projection is equalized, the first possible change occurs at order d+e+2
with the two orders of the cross product. -/
theorem second_direction (h : Comparison A B w z) (hd : First w d) (he : Second w d e)
    (h₁ : diff A B (2*d+2) = 0) :
    (∀ i < d+e+2, diff A B i = 0) ∧
    diff A B (d+e+2) = 4 * (↑(d+e+2 : ℕ):ℂ) * (project z (w d) (w e) : ℂ) := by
  have hz := first_eq h hd h₁
  refine ⟨fun _ hi => early_equal h (early_second hd he hz) hi,?_⟩
  rw [first_trace h _ (early_second hd he hz),at_second hd he hz]
  ring

private theorem coordinate_zero {q y : ℂ} (hq : q ≠ 0) (hy : (y*conj q).im ≠ 0)
    (h₁ : project z q q = 0) (h₂ : project z q y = 0) : z = 0 := by
  let X := z * conj q
  have hX : (X*conj q).re = 0 := by unfold X; rw [mul_assoc, ← map_mul]; exact h₁
  have hY : (X*conj y).re = 0 := by unfold X; rw [mul_assoc, ← map_mul]; exact h₂
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im] at hX hY
  rw [Complex.mul_im,Complex.conj_re,Complex.conj_im] at hy
  have hx : X = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re]
      apply mul_left_cancel₀ hy
      linear_combination y.im * hX - q.im * hY
    · rw [Complex.zero_im]
      apply mul_left_cancel₀ hy
      linear_combination -y.re * hX + q.re * hY
  exact (mul_eq_zero.mp hx).resolve_right (by simpa using hq)

/-- T16. Two moments suffice globally to distinguish the two candidates. -/
theorem recover_phase {z₁ z₂ : ℂ} (h : Comparison A B w (z₁-z₂))
    (hd : First w d) (he : Second w d e)
    (h₁ : (A^(2*d+2)).trace = (B^(2*d+2)).trace)
    (h₂ : (A^(d+e+2)).trace = (B^(d+e+2)).trace) : z₁=z₂ := by
  have E : diff A B (2*d+2) = 0 := sub_eq_zero.mpr h₁
  have F : diff A B (d+e+2) = 0 := sub_eq_zero.mpr h₂
  rw [(second_direction h hd he E).2] at F
  have hn : (↑(d+e+2 : ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq := (mul_eq_zero.mp F).resolve_left (mul_ne_zero (by norm_num) hn)
  exact sub_eq_zero.mp (coordinate_zero hd.1 he.1 (first_eq h hd E)
    (Complex.ofReal_eq_zero.mp heq))

private theorem all_equal (h : Comparison A B w z) (hz : ∀ i, drive w z i = 0) :
    A.charpolyRev = B.charpolyRev ∧ ∀ i, diff A B i = 0 := by
  refine ⟨?_,fun i => early_equal h (n:=i+1) (fun j _ => hz j) (by omega)⟩
  apply (Polynomial.coe_injective ℂ)
  apply PowerSeries.ext
  intro i
  have H := (determinant_lead h (n:=i) (fun j _ => hz j)).trans (hz i)
  rwa [map_sub,sub_eq_zero] at H

/-- Without walks, the reciprocal characteristic polynomial and all the moments are independent of
the phase. -/
theorem no_direction (h : Comparison A B w z) (hw : ∀ i, w i = 0) :
    A.charpolyRev = B.charpolyRev ∧ ∀ i, diff A B i = 0 := by
  apply all_equal h
  rintro (_|(_|i))
  · rfl
  · rfl
  simp [drive,project,hw]

/-- If all the walks are aligned, equalizing the first projection is necessary and sufficient to
equalize the whole spectrum. -/
theorem one_direction (h : Comparison A B w z) (hd : First w d)
    (he : ∀ i, (w i*conj (w d)).im = 0) :
    (A.charpolyRev = B.charpolyRev ∧ ∀ i, diff A B i = 0) ↔ project z (w d) (w d) = 0 := by
  refine ⟨fun H => first_eq h hd (H.2 _),fun hp => all_equal h ?_⟩
  rintro (_|(_|i))
  · rfl
  · rfl
  rw [drive,sum_eq_zero (fun j _ => vanishing hd.1 (he j) (he _) hp)]
  simp

/-- On a circle of fixed modulus, equalizing one projection leaves only the reflection relative to
the square product of the first walk. -/
theorem reflection {z₁ z₂ q : ℂ} (hq : q ≠ 0)
    (hn : Complex.normSq z₁ = Complex.normSq z₂) :
    project (z₁-z₂) q q = 0 ↔
      z₁=z₂ ∨ z₁*conj (q*q) = conj (z₂*conj (q*q)) := by
  rw [project,sub_mul,Complex.sub_re,sub_eq_zero]
  constructor
  · intro h
    have H : Complex.normSq (z₁*conj (q*q)) = Complex.normSq (z₂*conj (q*q)) := by
      rw [Complex.normSq_mul,Complex.normSq_mul,hn]
    rw [Complex.normSq_apply,Complex.normSq_apply,h] at H
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [pow_two] using add_left_cancel H :
        (z₁*conj (q*q)).im^2 = (z₂*conj (q*q)).im^2) with hi|hi
    · exact Or.inl (mul_right_cancel₀ (by simp [hq]) (Complex.ext h hi))
    · exact Or.inr (Complex.ext h hi)
  · rintro (rfl|he)
    · rfl
    · rw [he,Complex.conj_re]

end
end GHUX.Directions
