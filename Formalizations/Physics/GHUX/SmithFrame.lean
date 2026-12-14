/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SmithBinet

/-!
# Analytic frame of a minor of minimal order

The Cramer quotients with respect to a minor of finite minimal order extend analytically. The
resulting frame has an identity submatrix even at the singular point. The proof does not assume
constant rank.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Smith
open Matrix Filter
open scoped Topology ComplexConjugate

variable {S E I R : Type*} {x : ℝ} {f g : ℝ → ℂ}
variable [Fintype R] [DecidableEq R]
variable {A : ℝ → Matrix S E ℂ} {B : ℝ → Matrix E I ℂ}

theorem row_change (M : Matrix S E ℂ) (i : R → S) (j : R → E) (a : S) (r : R) :
    (M.submatrix (Function.update i r a) j).det =
      ((M.submatrix id j) * (M.submatrix i j).adjugate) a r := by
  have he : M.submatrix (Function.update i r a) j =
      (M.submatrix i j).updateRow r ((M.submatrix id j) a) := by
    ext k l
    by_cases hz : k=r
    · subst k
      simp
    · simp [hz]
  rw [he,← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose,
    mulVec_transpose]
  rfl

variable [Fintype S]

private theorem extended {i : R → S} {j : R → E} (ha : Regular A x)
    (hmin : analyticOrderAt (minor A i j) x = delta R A x)
    (hf : delta R A x ≠ ⊤) :
    ∃ G : ℝ → Matrix S R ℂ, Regular G x ∧
      ∀ᶠ y in 𝓝 x, (A y).submatrix id j * ((A y).submatrix i j).adjugate =
        minor A i j y • G y := by
  have hp : AnalyticAt ℝ (minor A i j) x := (ha.minor i j).determinant
  have hh (a : S) (r : R) : ∃ f : ℝ → ℂ, AnalyticAt ℝ f x ∧
      ∀ᶠ y in 𝓝 x, minor A (Function.update i r a) j y = f y * minor A i j y := by
    apply analytic_ratio _ hp (hmin ▸ hf) (hmin.trans_le (delta_le _ _ _ _))
    exact (ha.minor _ _).determinant
  choose g hg hge using hh
  let G := fun y => Matrix.of fun a r => g a r y
  refine ⟨G,fun a r => hg a r,?_⟩
  have he : ∀ᶠ y in 𝓝 x, ∀ a r, minor A (Function.update i r a) j y =
      G y a r * minor A i j y :=
    eventually_all.mpr fun a => eventually_all.mpr (hge a)
  filter_upwards [he] with y hy
  ext a r
  rw [← row_change,Matrix.smul_apply,smul_eq_mul,mul_comm]
  exact hy a r

theorem frame {i : R → S} {j : R → E} (ha : Regular A x)
    (hmin : analyticOrderAt (minor A i j) x = delta R A x)
    (hf : delta R A x ≠ ⊤) :
    ∃ G : ℝ → Matrix S R ℂ, Regular G x ∧ (G x).submatrix i id = 1 ∧
      ∀ᶠ y in 𝓝[≠] x, (A y).submatrix id j = G y * (A y).submatrix i j := by
  obtain ⟨G,hg,he⟩ := extended ha hmin hf
  have hp : AnalyticAt ℝ (minor A i j) x := (ha.minor i j).determinant
  have hn := hp.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun hz => hf (hmin.symm.trans (analyticOrderAt_eq_top.mpr hz)))
  have hh : ∀ᶠ y in 𝓝[≠] x, (A y).submatrix id j = G y * (A y).submatrix i j := by
    filter_upwards [hn,he.filter_mono nhdsWithin_le_nhds] with y hy hz
    have hu := congrArg (fun M => M * (A y).submatrix i j) hz
    change (A y).submatrix id j * ((A y).submatrix i j).adjugate * (A y).submatrix i j =
      (minor A i j y • G y) * (A y).submatrix i j at hu
    rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul] at hu
    exact smul_right_injective _ hy hu
  refine ⟨G,hg,?_,hh⟩
  have hi : ∀ᶠ y in 𝓝[≠] x, (G y).submatrix i id = 1 := by
    filter_upwards [hn,hh] with y hy hz
    let B := (A y).submatrix i j
    have hu : B = (G y).submatrix i id * B := by
      change B = (G y).submatrix i (Equiv.refl R) * B.submatrix (Equiv.refl R) id
      rw [submatrix_mul_equiv]
      exact congrArg (fun M => M.submatrix i id) hz
    have hm := congrArg (fun M => M*B⁻¹) hu
    change B * B⁻¹ = (G y).submatrix i id * B * B⁻¹ at hm
    rw [Matrix.mul_assoc,mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hy),Matrix.mul_one] at hm
    exact hm.symm
  ext a r
  have hu : (fun y => (G y).submatrix i id a r) =ᶠ[𝓝[≠] x] fun _ => (1:Matrix R R ℂ) a r :=
    hi.mono fun _ hy => congrArg (fun M => M a r) hy
  exact (punctured (hg (i a) r) analyticAt_const hu).eq_of_nhds

end GHUX.Smith
