/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoTan
public import Formalizations.Physics.GHUX.PesoDefs
public import Formalizations.Physics.GHUX.PesoInj
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Second part of `lem:peso`: rank five of the differential (GHU X, T8)

The derivative of `phi` in the direction `w` is `(E0,…,E4)` (`dd0 … dd4`); homogeneity in `f`
(`E*_hom`) to pass to `f = 1`; `tan_vec` kills the direction; the differential is injective and
therefore of rank five.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral.Parameters (phi coord ConsBox)

theorem dd0 (x w : Fin 5 → ℝ) :
    deriv (fun s : ℝ => phi (x + s • w) 0) 0 =
      E0 (x 0) (x 1) (x 2) (x 3) (x 4) (w 0) (w 1) (w 2) (w 3) (w 4) := by
  simp (disch := fun_prop) [phi, deriv_fun_mul, deriv_fun_add, E0, E0_0]
  ring

theorem dd1 (x w : Fin 5 → ℝ) :
    deriv (fun s : ℝ => phi (x + s • w) 1) 0 =
      E1 (x 0) (x 1) (x 2) (x 3) (x 4) (w 0) (w 1) (w 2) (w 3) (w 4) := by
  simp (disch := fun_prop) [phi, deriv_fun_mul, deriv_fun_add, deriv_fun_sub, E1, E1_0]
  ring

theorem dd2 (x w : Fin 5 → ℝ) :
    deriv (fun s : ℝ => phi (x + s • w) 2) 0 =
      E2 (x 0) (x 1) (x 2) (x 3) (x 4) (w 0) (w 1) (w 2) (w 3) (w 4) := by
  simp (disch := fun_prop) [phi, deriv_fun_mul, deriv_fun_add, deriv_fun_sub, E2, E2_0, E2_1, E2_2]
  ring

theorem dd3 (x w : Fin 5 → ℝ) :
    deriv (fun s : ℝ => phi (x + s • w) 3) 0 =
      E3 (x 0) (x 1) (x 2) (x 3) (x 4) (w 0) (w 1) (w 2) (w 3) (w 4) := by
  simp (disch := fun_prop) [phi, deriv_fun_mul, deriv_fun_add, deriv_fun_sub, E3, E3_0, E3_1,
    E3_2, E3_3, E3_4]
  ring

theorem dd4 (x w : Fin 5 → ℝ) :
    deriv (fun s : ℝ => phi (x + s • w) 4) 0 =
      E4 (x 0) (x 1) (x 2) (x 3) (x 4) (w 0) (w 1) (w 2) (w 3) (w 4) := by
  simp (disch := fun_prop) [phi, deriv_fun_mul, deriv_fun_add, deriv_fun_sub, E4, E4_0, E4_1,
    E4_2, E4_3, E4_4, E4_5, E4_6]
  ring

theorem phi_diff : Differentiable ℝ phi := by
  rw [differentiable_pi]
  intro i
  fin_cases i <;> simp [phi] <;> fun_prop

theorem fderiv_phi_apply (x w : Fin 5 → ℝ) (k : Fin 5) :
    (fderiv ℝ phi x w) k = deriv (fun s : ℝ => phi (x + s • w) k) 0 := by
  have h1 : HasFDerivAt phi (fderiv ℝ phi x) ((fun s : ℝ => x + s • w) 0) := by
    simpa using (phi_diff x).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
  have h3 := h1.comp_hasDerivAt (0:ℝ) h2
  exact ((hasDerivAt_pi.1 h3) k).deriv.symm

theorem ker_eqs (x w : Fin 5 → ℝ) (h : fderiv ℝ phi x w = 0) :
    E0 (x 0) (x 1) (x 2) (x 3) (x 4) (w 0) (w 1) (w 2) (w 3) (w 4) = 0 ∧
    E1 (x 0) (x 1) (x 2) (x 3) (x 4) (w 0) (w 1) (w 2) (w 3) (w 4) = 0 ∧
    E2 (x 0) (x 1) (x 2) (x 3) (x 4) (w 0) (w 1) (w 2) (w 3) (w 4) = 0 ∧
    E3 (x 0) (x 1) (x 2) (x 3) (x 4) (w 0) (w 1) (w 2) (w 3) (w 4) = 0 ∧
    E4 (x 0) (x 1) (x 2) (x 3) (x 4) (w 0) (w 1) (w 2) (w 3) (w 4) = 0 := by
  have h' : ∀ k, deriv (fun s : ℝ => phi (x + s • w) k) 0 = 0 := by
    intro k
    rw [← fderiv_phi_apply, h]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← dd0]; exact h' 0
  · rw [← dd1]; exact h' 1
  · rw [← dd2]; exact h' 2
  · rw [← dd3]; exact h' 3
  · rw [← dd4]; exact h' 4

theorem E0_hom (f t q r n df dt dq dr dn : ℝ) (hf : f ≠ 0) :
    E0 f t q r n df dt dq dr dn = f ^ 2 * E0 1 t q r n (df / f) dt dq dr dn := by
  simp only [E0, E0_0]; field_simp

theorem E1_hom (f t q r n df dt dq dr dn : ℝ) (hf : f ≠ 0) :
    E1 f t q r n df dt dq dr dn = f ^ 2 * E1 1 t q r n (df / f) dt dq dr dn := by
  simp only [E1, E1_0]; field_simp

theorem E2_hom (f t q r n df dt dq dr dn : ℝ) (hf : f ≠ 0) :
    E2 f t q r n df dt dq dr dn = f ^ 4 * E2 1 t q r n (df / f) dt dq dr dn := by
  simp only [E2, E2_0, E2_1, E2_2]; field_simp

theorem E3_hom (f t q r n df dt dq dr dn : ℝ) (hf : f ≠ 0) :
    E3 f t q r n df dt dq dr dn = f ^ 6 * E3 1 t q r n (df / f) dt dq dr dn := by
  simp only [E3, E3_0, E3_1, E3_2, E3_3, E3_4]; field_simp

theorem E4_hom (f t q r n df dt dq dr dn : ℝ) (hf : f ≠ 0) :
    E4 f t q r n df dt dq dr dn = f ^ 8 * E4 1 t q r n (df / f) dt dq dr dn := by
  simp only [E4, E4_0, E4_1, E4_2, E4_3, E4_4, E4_5, E4_6]; field_simp

/-- The differential of `phi` is injective at every point of `ConsBox`. -/
theorem fderiv_phi_inj (x : Fin 5 → ℝ) (hx : x ∈ ConsBox) :
    Function.Injective (fderiv ℝ phi x : (Fin 5 → ℝ) → (Fin 5 → ℝ)) := by
  obtain ⟨p, hp, -, rfl⟩ := hx
  have hc : ∀ p : Parameters, coord p = ![p.f, p.t, p.q, p.r, p.m ^ 2] := fun p => rfl
  refine (injective_iff_map_eq_zero (fderiv ℝ phi _)).2 ?_
  intro w hw
  have hk := ker_eqs (coord p) w hw
  rw [hc] at hk
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk
  obtain ⟨hf, -⟩ := hp.f
  obtain ⟨ht, ht'⟩ := hp.t
  obtain ⟨hq, hq'⟩ := hp.q
  obtain ⟨hr, hr'⟩ := hp.r
  obtain ⟨hm, hm'⟩ := hp.m
  have hf0 : p.f ≠ 0 := by linarith
  obtain ⟨k0, k1, k2, k3, k4⟩ := hk
  rw [E0_hom _ _ _ _ _ _ _ _ _ _ hf0] at k0
  rw [E1_hom _ _ _ _ _ _ _ _ _ _ hf0] at k1
  rw [E2_hom _ _ _ _ _ _ _ _ _ _ hf0] at k2
  rw [E3_hom _ _ _ _ _ _ _ _ _ _ hf0] at k3
  rw [E4_hom _ _ _ _ _ _ _ _ _ _ hf0] at k4
  have hp2 : ∀ (m : ℕ), p.f ^ m ≠ 0 := fun m => pow_ne_zero m hf0
  have k0' := (mul_eq_zero.mp k0).resolve_left (hp2 2)
  have k1' := (mul_eq_zero.mp k1).resolve_left (hp2 2)
  have k2' := (mul_eq_zero.mp k2).resolve_left (hp2 4)
  have k3' := (mul_eq_zero.mp k3).resolve_left (hp2 6)
  have k4' := (mul_eq_zero.mp k4).resolve_left (hp2 8)
  have e : (2 * (w 0 / p.f)) / 2 = w 0 / p.f := by ring
  have := tan_vec p.t p.q p.r (p.m ^ 2) (2 * (w 0 / p.f)) (w 1) (w 2) (w 3) (w 4) ht ht' hq hq' hr hr'
    (by positivity) (by nlinarith) (by rw [e]; exact k0') (by rw [e]; exact k1')
    (by rw [e]; exact k2') (by rw [e]; exact k3') (by rw [e]; exact k4')
  obtain ⟨h0, h1, h2, h3, h4⟩ := this
  have hw0 : w 0 = 0 := by
    have : w 0 / p.f = 0 := by linarith
    rcases div_eq_zero_iff.mp this with h | h
    · exact h
    · exact absurd h hf0
  funext i
  fin_cases i <;> simp [hw0, h1, h2, h3, h4]

end GHUX.Spectral.Peso
