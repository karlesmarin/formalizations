/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Readings

/-!
# Cubic factorization and lengths of the three lines

The factorization of the obstruction as σρ(σ+ρ) is proved, using that the phase products for the
muon and tau are real. For positive weights and oriented areas J,J,−J with J nonzero the
coefficient does not vanish if the cross product has no zeros. The rays are normalized by |J|.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.ThreeTests
noncomputable section
open scoped ComplexConjugate
open GHUX.Secant

variable {r s p W : R3} {z : X} {J : ℝ}

def orient (J : ℝ) : R3 := ![J,J,-J]
def aligned (z : X) := (z 0*z 1*conj (z 2)).im = 0

structure Coeff (W : R3) (z : X) (J : ℝ) : Prop where
  pos : ∀ i, 0 < W i
  nz : J ≠ 0
  area : ∀ i, W i*(z i).im = orient J i
  mu : aligned z
  tau : aligned (-1-z)

def axes (p W : R3) (z : X) : Fin 3 → X :=
  ![ray p W z 0 (-1),ray p W z 1 0,ray p W z 1 (-1)]

def flavour (z : X) : Fin 3 → X := ![1,z,-1-z]
def legs (p : R3) (z : X) (i : Fin 3) : R3 := fun j => |p j| * ‖flavour z i j‖

private theorem factor (a b c : ℂ) (u v w σ ρ : ℝ)
    (hm : (a*b*conj c).im = 0)
    (ht : ((-1-a)*(-1-b)*conj (-1-c)).im = 0) :
    P (coord u a σ ρ) (coord v b σ ρ) (coord w c σ ρ) =
      u*v*w*(a.im+b.im-c.im)*σ*ρ*(σ+ρ) := by
  simp only [P,coord,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,
    Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,zero_mul,mul_zero,
    add_zero,zero_add,sub_zero,zero_sub,mul_one,neg_zero] at hm ht ⊢
  linear_combination u*v*w*((σ^3+σ^2*ρ)*hm+σ^2*ρ*ht)

namespace Coeff

theorem weighted_ne (h : Coeff W z J) (i : Fin 3) : W i*(z i).im ≠ 0 := by
  rw [h.area]
  fin_cases i <;> simp [orient,h.nz]

theorem coeff_ne (h : Coeff W z J) : (z 0).im+(z 1).im-(z 2).im ≠ 0 := by
  have ha : W 0*(z 0).im = J := h.area 0
  have hb : W 1*(z 1).im = J := h.area 1
  have hc : W 2*(z 2).im = -J := h.area 2
  have he : ((z 0).im+(z 1).im-(z 2).im)*(W 0*W 1*W 2) =
      J*(W 1*W 2 + W 0*W 2 + W 0*W 1) := by
    linear_combination W 1*W 2*ha+W 0*W 2*hb-W 0*W 1*hc
  have hx := h.pos 0
  have hy := h.pos 1
  have hz := h.pos 2
  apply left_ne_zero_of_mul (b := W 0*W 1*W 2)
  rw [he]
  exact mul_ne_zero h.nz (by positivity)

theorem factorization (h : Coeff W z J) (p : R3) (σ ρ : ℝ) :
    cubic (ray p W z σ ρ) = gain p W z 0 * gain p W z 1 * gain p W z 2 *
      ((z 0).im+(z 1).im-(z 2).im) * σ * ρ * (σ+ρ) :=
  factor (z 0) (z 1) (z 2) _ _ _ σ ρ h.mu h.tau

theorem cubic_iff (h : Coeff W z J) (hp : ∀ j, p j ≠ 0) (σ ρ : ℝ) :
    cubic (ray p W z σ ρ) = 0 ↔ σ=0 ∨ ρ=0 ∨ σ+ρ=0 := by
  have hg (j) : gain p W z j ≠ 0 := div_ne_zero (hp j) (h.weighted_ne _)
  rw [h.factorization]
  simp [mul_eq_zero,hg,h.coeff_ne,or_assoc]

theorem coord_length (h : Coeff W z J) (p : R3) (σ ρ : ℝ) (i : Fin 3) :
    |J| * ‖ray p W z σ ρ i‖ = |p i| * ‖conj (z i)*σ-ρ‖ := by
  have hj : |W i*(z i).im| = |J| := by
    rw [h.area]
    fin_cases i <;> simp [orient]
  rw [ray,coord,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,gain,abs_div,hj,← mul_assoc,mul_div_cancel₀ _ (abs_ne_zero.mpr h.nz)]

theorem axes_length (h : Coeff W z J) (p : R3) (i j : Fin 3) :
    legs p z i j = |J| * ‖axes p W z i j‖ := by
  fin_cases i
  · change |p j| * ‖(1:ℂ)‖ = |J| * ‖ray p W z 0 (-1) j‖
    simp [h.coord_length]
  · change |p j| * ‖z j‖ = |J| * ‖ray p W z 1 0 j‖
    simp [h.coord_length]
  · change |p j| * ‖-1-z j‖ = |J| * ‖ray p W z 1 (-1) j‖
    rw [h.coord_length]
    have he : conj (z j)*(↑(1:ℝ):ℂ)-↑(-1:ℝ) = -conj (-1-z j) := by simp
    rw [he,norm_neg,Complex.norm_conj]

theorem full_axes (h : Coeff W z J) (hp : ∀ j, p j ≠ 0) (i : Fin 3) :
    full (axes p W z i) := by
  intro j hj
  have ha := h.axes_length p i j
  rw [hj,norm_zero,mul_zero,legs] at ha
  have hz := norm_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (abs_ne_zero.mpr (hp j)))
  have hb := right_ne_zero_of_mul (h.weighted_ne j)
  fin_cases i
  · exact one_ne_zero (show (1:ℂ) = 0 from hz)
  · exact hb (by rw [show z j = 0 from hz,Complex.zero_im])
  · have hh : -1-z j = 0 := hz
    exact hb (by rw [← sub_eq_zero.mp hh]; simp)

theorem three_rays (h : Coeff W z J) (hp : ∀ j, normal r s j ≠ 0) :
    Rays (measures r s W z) (axes (normal r s) W z) where
  nz := h.full_axes hp
  active := by
    intro i
    apply (kernel (hp 0) h.weighted_ne).mpr
    fin_cases i
    · exact ⟨0,-1,rfl⟩
    · exact ⟨1,0,rfl⟩
    · exact ⟨1,-1,rfl⟩
  flat := by
    intro i
    fin_cases i
    · exact (h.cubic_iff hp 0 (-1)).mpr (by simp)
    · exact (h.cubic_iff hp 1 0).mpr (by simp)
    · exact (h.cubic_iff hp 1 (-1)).mpr (by simp)
  apart := by
    intro i j t he
    fin_cases i <;> fin_cases j <;> first | rfl | (
      simp [axes,ray_scale] at he
      obtain ⟨ha,hb⟩ := ray_inj (hp 0) h.weighted_ne he
      exfalso
      linarith only [ha,hb])
  all := by
    intro u _ hu hc
    obtain ⟨σ,ρ,rfl⟩ := (kernel (hp 0) h.weighted_ne).mp hu
    rcases (h.cubic_iff hp σ ρ).mp hc with h0|h0|h0
    · exact ⟨0,-ρ,by simp [axes,ray_scale,h0,-neg_smul]⟩
    · exact ⟨1,σ,by simp [axes,ray_scale,h0]⟩
    · exact ⟨2,σ,by simp [axes,ray_scale,eq_neg_of_add_eq_zero_right h0]⟩

theorem three_tests (h : Coeff W z J) (hp : ∀ j, normal r s j ≠ 0) :
    (collisions (measures r s W z)).Finite ∧
    (collisions (measures r s W z)).ncard =
      {i | margin (legs (normal r s) z i) < 0}.ncard ∧
    (BiLip (measures r s W z) ↔ ∀ i, 0 < margin (legs (normal r s) z i)) :=
  (h.three_rays hp).tests (abs_pos.mpr h.nz) (h.axes_length _)

end Coeff
end
end GHUX.ThreeTests
