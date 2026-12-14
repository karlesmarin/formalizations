/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.BoundaryChoice

/-!
# Determinant and norm of the projected masses

The masses include the common scales, the adjunction of the two orthonormal blocks and arbitrary
unitary changes of basis. In the linear model of local kernels, the singular alternative, the
parity restriction, all attainable exponents and the lepton bound for at least one copy are
proved. The scales C₊, C₋ and G are assumed positive.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C : Matrix ι ι ℂ} {l : Bool} {k : ι → Fin 4}

variable {u d G : ℝ} (U V W : unitaryGroup ι ℂ)

def mass (a G : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * ((↑(a*G) : ℂ) • Aᴴ) * (V : Matrix ι ι ℂ)

theorem mass_norm (hu : 0 < u) (hg : 0 < G) (A : Matrix ι ι ℂ) :
    ‖mass U V u G A‖ = u*G * ‖A‖ := by
  rw [mass,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,
    norm_smul,l2_opNorm_conjTranspose,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos hu hg)]

theorem mass_det (hu : 0 < u) (hg : 0 < G) (A : Matrix ι ι ℂ) :
    ‖(mass U V u G A).det‖ = (u*G)^(Fintype.card ι) * ‖A.det‖ := by
  have h (T : unitaryGroup ι ℂ) : ‖(T : Matrix ι ι ℂ).det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (det_of_mem_unitary T.property)
  rw [mass,det_mul,det_mul,det_smul,det_conjTranspose,norm_mul,norm_mul,norm_mul,
    h,h,norm_star,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hu hg),
    one_mul,mul_one]

theorem mass_zero (hu : 0 < u) (hg : 0 < G) (A : Matrix ι ι ℂ) :
    (mass U V u G A).det = 0 ↔ A.det = 0 := by
  rw [← norm_eq_zero,mass_det U V hu hg,mul_eq_zero,
    or_iff_right (pow_ne_zero _ (mul_pos hu hg).ne'),norm_eq_zero]

def quotient (u d : ℝ) (M N : Matrix ι ι ℂ) :=
  (u/d)^(2 * Fintype.card ι) * ‖N.det / M.det‖^2

theorem formula (hu : 0 < u) (hd : 0 < d) (hg : 0 < G) (h : Local l k A B C)
    (hc : C.det ≠ 0) :
    quotient u d (mass U V u G A) (mass U W d G B) =
      base l ^ (∑ i, weight l (k i)) := by
  obtain ⟨ha,_,hb⟩ := h.regular hc
  have hn := (norm_pos_iff.mpr ha).ne'
  have he : (u/d)^Fintype.card ι *
      ((d*G)^Fintype.card ι * ‖B.det‖ / ((u*G)^Fintype.card ι * ‖A.det‖)) =
      ‖∏ i, slope l (k i)‖ := by
    rw [hb,norm_mul,div_pow,mul_pow,mul_pow]
    field_simp
  rw [quotient,norm_div,mass_det U W hd hg,mass_det U V hu hg,Nat.mul_comm 2,
    pow_mul,← mul_pow,he,total_weight]

theorem projected_masses (hu : 0 < u) (hd : 0 < d) (hg : 0 < G)
    (h : Local l k A B C) :
    let M := mass U V u G A
    let N := mass U W d G B
    (M.det = 0 ∧ N.det = 0 ∧ ‖M‖ = u*G ∧ ‖N‖ = d*G) ∨
    (M.det ≠ 0 ∧ N.det ≠ 0 ∧
      ∃ m : ℤ, valid l (Fintype.card ι) m ∧ quotient u d M N = base l ^ m) := by
  dsimp only
  by_cases hc : C.det = 0
  · obtain ⟨ha,hb,hx,hy⟩ := h.split hc
    left
    rw [mass_zero U V hu hg,mass_zero U W hd hg,mass_norm U V hu hg,
      mass_norm U W hd hg,hx,hy,mul_one,mul_one]
    exact ⟨ha,hb,rfl,rfl⟩
  · obtain ⟨ha,hb,_⟩ := h.regular hc
    right
    refine ⟨?_,?_,_,total_valid l k,formula U V W hu hd hg h hc⟩
    · exact mt (mass_zero U V hu hg _).mp ha
    · exact mt (mass_zero U W hd hg _).mp hb

theorem all_exponents {m : ℤ} (hu : 0 < u) (hd : 0 < d) (hg : 0 < G)
    (hm : valid l (Fintype.card ι) m) :
    ∃ (k : ι → Fin 4) (A B : Matrix ι ι ℂ), Local l k A B 1 ∧
      (mass U V u G A).det ≠ 0 ∧ (mass U W d G B).det ≠ 0 ∧
      quotient u d (mass U V u G A) (mass U W d G B) = base l ^ m := by
  obtain ⟨k,hk⟩ := (reachable _ _ _).mp hm
  obtain ⟨A,B,h,ha,hb⟩ := diagonal_model l (k ∘ Fintype.equivFin ι)
  refine ⟨_,A,B,h,mt (mass_zero U V hu hg _).mp ha,mt (mass_zero U W hd hg _).mp hb,?_⟩
  rw [formula U V W hu hd hg h (by rw [det_one]; exact one_ne_zero)]
  have he := Equiv.sum_comp (Fintype.equivFin ι) (fun i => weight l (k i))
  exact congrArg (fun r : ℤ => base l ^ r) (he.trans hk)

theorem electron_bound [Nonempty ι] (hg : 0 < G) (h : Local true k A B C) :
    G / Real.sqrt 6 ≤ ‖mass U V (Real.sqrt (3/2)) G B‖ := by
  rw [mass_norm U V (Real.sqrt_pos.mpr (by norm_num)) hg]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left h.lepton_bound (sq_nonneg G)]

end GHUX.Boundary
