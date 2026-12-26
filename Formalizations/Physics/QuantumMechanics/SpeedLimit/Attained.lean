/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.QuantumMechanics.SpeedLimit.LabFrame

/-!
# When the time floor `π / 4` is attained

If a free state `g` is orthogonal to its image `S g` under a self-adjoint linear involution `S`,
then `t = (g - S g) / √2` is an odd unit vector, and a constant symmetric generator of norm at most
`J > 0` takes `g` to `t` in time `π / (4 J)`. That less time is impossible is proved in the floor
modules, not here. Examples (not formalized here): a point mass at `k ≠ -k` over a finite ring, and
the product state `|01⟩` with the swap. It does not apply to Gaussian or coherent states, where
`⟪g, S g⟫ > 0`.

## Main results

* `QSL.Attained.attained`: the floor is attained whenever some free state is orthogonal to its mirror image

## References

* W. Dür, G. Vidal, J. I. Cirac, N. Linden, S. Popescu, *Entanglement capabilities of nonlocal
  Hamiltonians*, Phys. Rev. Lett. 87 (2001) 137901.
-/

@[expose] public section

noncomputable section

open QSL.LabFrame Complex

namespace QSL.Attained

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The generator of the rotation in the plane of `a` and `b`. -/
def rot (J : ℝ) (a b : E) : E →ₗ[ℂ] E where
  toFun x := (J * I * inner ℂ b x) • a - (J * I * inner ℂ a x) • b
  map_add' x y := by simp only [inner_add_right]; module
  map_smul' c x := by simp only [inner_smul_right, RingHom.id_apply]; module

lemma rot_apply (J : ℝ) (a b x : E) :
    rot J a b x = (J * I * inner ℂ b x) • a - (J * I * inner ℂ a x) • b := rfl

theorem rot_symm (J : ℝ) (a b x y : E) :
    inner ℂ (rot J a b x) y = inner ℂ x (rot J a b y) := by
  rw [rot_apply, rot_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, map_mul, map_mul, map_mul, map_mul, inner_conj_symm,
    inner_conj_symm, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem norm_rot_le {J : ℝ} (hJ : 0 ≤ J) {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℂ a b = 0) (x : E) : ‖rot J a b x‖ ≤ J * ‖x‖ := by
  have hba : inner ℂ b a = 0 := inner_eq_zero_symm.1 hab
  have haa : inner ℂ a a = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have hbb : inner ℂ b b = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hb]; simp
  have py : ∀ p q : ℂ, ‖p • a + q • b‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    intro p q
    have h := @norm_add_sq ℂ E _ _ _ (p • a) (q • b)
    rw [inner_smul_left, inner_smul_right, hab, norm_smul, norm_smul, ha, hb] at h
    simpa using h
  set p := inner ℂ a x with hp
  set q := inner ℂ b x with hq
  have hbes : ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := @norm_add_sq ℂ E _ _ _ (p • a + q • b) (x - (p • a + q • b))
    have h0 : inner ℂ (p • a + q • b) (x - (p • a + q • b)) = 0 := by
      simp only [inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, hab, hba, haa, hbb, ← hp, ← hq]
      ring
    rw [h0, add_sub_cancel, py] at h
    have := sq_nonneg ‖x - (p • a + q • b)‖
    simp only [map_zero, mul_zero, add_zero] at h
    linarith
  have h1 : ‖rot J a b x‖ ^ 2 ≤ (J * ‖x‖) ^ 2 := by
    rw [rot_apply, sub_eq_add_neg, ← neg_smul, py]
    simp only [norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hJ,
      mul_pow]
    nlinarith [sq_nonneg J]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

/-- The rotating state. -/
def path (J : ℝ) (a b : E) (t : ℝ) : E :=
  ((Real.cos (J * t) : ℝ) : ℂ) • a - ((Real.sin (J * t) : ℝ) : ℂ) • b

theorem path_deriv (J : ℝ) {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℂ a b = 0) (t : ℝ) :
    HasDerivAt (path J a b) (-(I • rot J a b (path J a b t))) t := by
  have hba : inner ℂ b a = 0 := inner_eq_zero_symm.1 hab
  have haa : inner ℂ a a = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have hbb : inner ℂ b b = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hb]; simp
  have hl : HasDerivAt (fun r : ℝ => J * r) J t := by
    simpa using (hasDerivAt_id t).const_mul J
  have h := (hl.cos.ofReal_comp.smul_const a).sub (hl.sin.ofReal_comp.smul_const b)
  refine HasDerivAt.congr_deriv h ?_
  rw [rot_apply, path, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_smul_right, haa, hbb, hab, hba, smul_sub, smul_smul, smul_smul]
  push_cast
  have e1 : ∀ z : ℂ, I * (J * I * z) = -(J * z) := by
    intro z; linear_combination (J * z) * I_mul_I
  rw [e1, e1]
  module

/-- **The floor is attained** whenever some free state is orthogonal to its mirror image. The start
is `g`, the target `t = (g - S g) / √2` is an odd unit vector, `B` is symmetric with `‖B‖ ≤ J`, and
the time is `π / (4 J)`. That less time is impossible is the floor, proved in the other modules. -/
theorem attained (S : E →ₗ[ℂ] E) (hS : ∀ u v, inner ℂ (S u) v = inner ℂ u (S v))
    (hS2 : ∀ u, S (S u) = u) {g : E} (hg : ‖g‖ = 1) (horth : inner ℂ g (S g) = 0)
    {J : ℝ} (hJ : 0 < J) :
    ∃ (B : E →ₗ[ℂ] E) (χ : ℝ → E) (t : E),
      (∀ u v, inner ℂ (B u) v = inner ℂ u (B v)) ∧ (∀ v, ‖B v‖ ≤ J * ‖v‖) ∧
      (∀ r, HasDerivAt χ (-(I • B (χ r))) r) ∧ χ 0 = g ∧
      χ (Real.pi / 4 / J) = t ∧ t = ((√2 / 2 : ℝ) : ℂ) • (g - S g) ∧ ‖t‖ = 1 ∧ S t = -t := by
  have hSg : ‖S g‖ = 1 := by
    have h : ‖S g‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, hS, hS2]
    rw [hg] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h
  have hd := path_deriv J hg hSg horth
  have h0 : path J g (S g) 0 = g := by simp [path]
  have hsol : Solves (⊤ : Submodule ℂ E) (fun _ => (rot J g (S g)).comp (⊤ : Submodule ℂ E).subtype)
      (fun r => ⟨path J g (S g) r, Submodule.mem_top⟩) :=
    ⟨fun _ u v => rot_symm J g (S g) u v, hd⟩
  refine ⟨rot J g (S g), path J g (S g), _, rot_symm J g (S g), norm_rot_le hJ.le hg hSg horth, hd,
    h0, rfl, ?_, ?_, ?_⟩
  · have e : J * (Real.pi / 4 / J) = Real.pi / 4 := by field_simp
    rw [path, e, Real.cos_pi_div_four, Real.sin_pi_div_four, smul_sub]
  · have := hsol.norm_eq (Real.pi / 4 / J)
    simpa [h0, hg] using this
  · have e : J * (Real.pi / 4 / J) = Real.pi / 4 := by field_simp
    rw [path, e, Real.cos_pi_div_four, Real.sin_pi_div_four, map_sub, map_smul, map_smul, hS2]
    abel

end QSL.Attained
