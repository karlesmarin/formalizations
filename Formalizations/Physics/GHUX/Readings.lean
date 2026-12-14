/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Rays
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Real kernel of four intensities on two windows

The real linear map of the electron-electron and electron-muon measurements is constructed for two
windows with the same acceptances. With nonzero first component of the cross product and nonzero
imaginary weights, the kernel is parametrized injectively by two reals.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.ThreeTests
noncomputable section
open scoped ComplexConjugate
open GHUX.Secant

abbrev R3 := Fin 3 → ℝ
abbrev Data4 := (ℝ × ℝ) × (ℝ × ℝ)

def normal (r s : R3) : R3 := ![r 1*s 2-r 2*s 1,r 2*s 0-r 0*s 2,r 0*s 1-r 1*s 0]
def row (r x : R3) := r 0*x 0+r 1*x 1+r 2*x 2
def obs (W : R3) (z x : X) : R3 := fun i => W i*(z i*x i).re

def measures (r s W : R3) (z : X) : X →L[ℝ] Data4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => ((row r (obs W 1 x),row s (obs W 1 x)),
      (row r (obs W z x),row s (obs W z x)))
    map_add' := by
      intro x y
      ext <;> simp only [Prod.fst_add,Prod.snd_add,row,obs,Pi.add_apply,mul_add,
        Complex.add_re] <;> ring
    map_smul' := by
      intro a x
      ext <;> simp [row,obs,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring
  }

variable {r s p W : R3} {z h : X} {σ ρ : ℝ}

theorem cross_kernel (hp : normal r s 0 ≠ 0) (x : R3) :
    row r x = 0 ∧ row s x = 0 ↔ ∃ σ : ℝ, ∀ i, x i = normal r s i * σ := by
  constructor
  · rintro ⟨hr,hs⟩
    refine ⟨x 0/normal r s 0,?_⟩
    intro i
    rw [← mul_div_assoc,eq_div_iff hp]
    fin_cases i
    · exact mul_comm _ _
    · change x 1*(r 1*s 2-r 2*s 1) = (r 2*s 0-r 0*s 2)*x 0
      unfold row at hr hs
      linear_combination s 2*hr - r 2*hs
    · change x 2*(r 1*s 2-r 2*s 1) = (r 0*s 1-r 1*s 0)*x 0
      unfold row at hr hs
      linear_combination r 1*hs - s 1*hr
  · rintro ⟨σ,he⟩
    constructor <;> simp [row,he,normal] <;> ring

def gain (p W : R3) (z : X) : R3 := fun i => p i/(W i*(z i).im)

def coord (k : ℝ) (z : ℂ) (σ ρ : ℝ) := (k:ℂ)*Complex.I*(conj z*σ - ρ)

def ray (p W : R3) (z : X) (σ ρ : ℝ) : X := fun i => coord (gain p W z i) (z i) σ ρ

theorem coord_system {k a : ℝ} {v x : ℂ} (ha : a*v.im ≠ 0) :
    a*x.re = k*σ ∧ a*(v*x).re = k*ρ ↔ x = coord (k/(a*v.im)) v σ ρ := by
  have hn := left_ne_zero_of_mul ha
  have hi := right_ne_zero_of_mul ha
  have he : (coord (k/(a*v.im)) v σ ρ).re = k*σ/a ∧
      (coord (k/(a*v.im)) v σ ρ).im = k*(v.re*σ-ρ)/(a*v.im) := by
    constructor <;> simp only [coord,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
      Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im] <;> field_simp <;> ring
  rw [Complex.ext_iff,he.1,he.2,eq_div_iff hn,eq_div_iff ha,Complex.mul_re]
  constructor
  · rintro ⟨hr,hs⟩
    exact ⟨by linarith only [hr], by linear_combination v.re*hr - hs⟩
  · rintro ⟨hr,hs⟩
    exact ⟨by linarith only [hr], by linear_combination v.re*hr - hs⟩

theorem read_ray (hp : ∀ i, W i*(z i).im ≠ 0) (p : R3) (σ ρ : ℝ) (i : Fin 3) :
    W i*(ray p W z σ ρ i).re = p i*σ ∧ W i*(z i*ray p W z σ ρ i).re = p i*ρ :=
  (coord_system (hp i)).mpr rfl

theorem kernel (hn : normal r s 0 ≠ 0) (hp : ∀ i, W i*(z i).im ≠ 0) :
    measures r s W z h = 0 ↔ ∃ σ ρ : ℝ, h = ray (normal r s) W z σ ρ := by
  change ((row r (obs W 1 h),row s (obs W 1 h)),(row r (obs W z h),row s (obs W z h))) =
    ((0,0),(0,0)) ↔ _
  rw [Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq,cross_kernel hn,cross_kernel hn]
  constructor
  · rintro ⟨⟨σ,ha⟩,⟨ρ,hb⟩⟩
    refine ⟨σ,ρ,?_⟩
    funext i
    exact (coord_system (hp i)).mp ⟨by simpa [obs] using ha i,hb i⟩
  · rintro ⟨σ,ρ,rfl⟩
    refine ⟨⟨σ,?_⟩,⟨ρ,?_⟩⟩
    · intro i
      simpa [obs] using (read_ray hp (normal r s) σ ρ i).1
    · exact fun i => (read_ray hp (normal r s) σ ρ i).2

theorem ray_scale (p W : R3) (z : X) (σ ρ t : ℝ) :
    t • ray p W z σ ρ = ray p W z (t*σ) (t*ρ) := by
  ext i : 1
  simp only [ray,coord,Pi.smul_apply,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem ray_inj (hn : p 0 ≠ 0) (hp : ∀ i, W i*(z i).im ≠ 0)
    {s t : ℝ} (he : ray p W z σ ρ = ray p W z s t) : σ=s ∧ ρ=t := by
  have hh := read_ray hp p σ ρ 0
  rw [he] at hh
  have ht := read_ray hp p s t 0
  exact ⟨mul_left_cancel₀ hn (hh.1.symm.trans ht.1),mul_left_cancel₀ hn (hh.2.symm.trans ht.2)⟩

end
end GHUX.ThreeTests
