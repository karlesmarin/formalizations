/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDual2
public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# `th:peso` (2), naturality and derivative by dual numbers (GHU X, T8)

`psiR` commutes with the homomorphisms of `ℝ`-algebras (`map_psiR`); hence the directional
derivative of a generic polynomial function is the `ε` part of its evaluation at
`x + ε w` (`fderiv_eq_snd`).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral

noncomputable section

section Nat
variable {R R' : Type*} [CommRing R] [Algebra ℝ R] [CommRing R'] [Algebra ℝ R']
  (φ : R →ₐ[ℝ] R')

theorem map_k16 : φ (k16 R) = k16 R' := by simp [k16]

theorem map_AR (t : R) : φ (AR t) = AR (φ t) := by simp [AR, map_ofNat]

theorem map_DR (t q r N : R) : φ (DR t q r N) = DR (φ t) (φ q) (φ r) (φ N) := by
  simp [DR, map_AR, map_k16]

theorem map_FR (t q r N : R) : φ (FR t q r N) = FR (φ t) (φ q) (φ r) (φ N) := by
  simp [FR, map_AR, map_ofNat]

theorem map_IR (q r : R) : φ (IR q r) = IR (φ q) (φ r) := by simp [IR, map_ofNat]

theorem map_cR (t q r N s v b : R) (k : ℕ) :
    φ (cR t q r N s v b k) = cR (φ t) (φ q) (φ r) (φ N) (φ s) (φ v) (φ b) k := by
  by_cases hk : k ≤ 9
  · interval_cases k <;> simp [cR, map_DR, map_FR, map_IR, map_AR, map_ofNat]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 10 := ⟨k - 10, by omega⟩
    simp [cR]

theorem map_rawR (A : R) (c : ℕ → R) (k : ℕ) :
    φ (rawR A c k) = rawR (φ A) (fun i => φ (c i)) k := by
  by_cases hk : k ≤ 9
  · interval_cases k <;> simp [rawR, map_ofNat]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 10 := ⟨k - 10, by omega⟩
    simp [rawR]

theorem map_dataR (f t q r N s v b : R) (k : ℕ) :
    φ (dataR f t q r N s v b k) =
      dataR (φ f) (φ t) (φ q) (φ r) (φ N) (φ s) (φ v) (φ b) k := by
  have : (fun i => φ (cR t q r N s v b i)) = cR (φ t) (φ q) (φ r) (φ N) (φ s) (φ v) (φ b) :=
    funext fun i => map_cR φ t q r N s v b i
  simp only [dataR, map_mul, map_pow, map_rawR, map_AR, this]

theorem map_TnR (d : ℕ → R) (k : ℕ) : φ (TnR d k) = TnR (fun i => φ (d i)) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [TnR]
    | succ n =>
      rw [TnR, TnR]
      have hsum : φ (∑ i : Fin n, TnR d (i + 1) * d (n - i)) =
          ∑ i : Fin n, TnR (fun i => φ (d i)) (i + 1) * φ (d (n - i)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, ih (i + 1) (by omega)]
      simp only [map_sub, map_mul, map_neg, map_add, map_natCast, map_one, hsum]

theorem map_psiR (x : Fin 7 → R) (j : Fin 10) :
    φ (psiR x j) = psiR (fun i => φ (x i)) j := by
  have : (fun i => φ (dataR (x 0) (x 1) (x 2) (x 3) (x 4) (x 5 + x 6) (x 5 * x 6) (x 6) i)) =
      dataR (φ (x 0)) (φ (x 1)) (φ (x 2)) (φ (x 3)) (φ (x 4)) (φ (x 5) + φ (x 6))
        (φ (x 5) * φ (x 6)) (φ (x 6)) := by
    funext i
    rw [map_dataR]
    simp
  unfold psiR
  split_ifs
  · simp [ZR, map_k16]
  · rw [map_TnR, this]

end Nat

/-! ### Directional derivative as the `ε` part -/

open Polynomial in
theorem snd_aeval_eps (G : Polynomial ℝ) :
    (Polynomial.aeval (DualNumber.eps : DualNumber ℝ) G).snd = G.coeff 1 := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    rcases n with _ | _ | n
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · simp [DualNumber.snd_eps, TrivSqZeroExt.algebraMap_eq_inl]
    · have : (DualNumber.eps : DualNumber ℝ) ^ (n + 2) = 0 := by
        rw [pow_add, DualNumber.eps_pow_two, mul_zero]
      simp [this, Polynomial.coeff_monomial]

theorem inl_add_inl_mul_eps (a b : ℝ) :
    (TrivSqZeroExt.inl a : DualNumber ℝ) + TrivSqZeroExt.inl b * DualNumber.eps =
      TrivSqZeroExt.inl a + TrivSqZeroExt.inr b := by
  ext
  · simp [DualNumber.fst_eps]
  · simp [DualNumber.snd_eps, DualNumber.fst_eps]

theorem fderiv_eq_snd {n m : ℕ}
    (F : ∀ (R : Type) [CommRing R] [Algebra ℝ R], (Fin n → R) → Fin m → R)
    (hnat : ∀ (R R' : Type) [CommRing R] [Algebra ℝ R] [CommRing R'] [Algebra ℝ R']
      (φ : R →ₐ[ℝ] R') (x : Fin n → R) (j : Fin m), φ (F R x j) = F R' (fun i => φ (x i)) j)
    (hdiff : Differentiable ℝ (F ℝ)) (x w : Fin n → ℝ) (j : Fin m) :
    (fderiv ℝ (F ℝ) x w) j =
      (F (DualNumber ℝ) (fun i => TrivSqZeroExt.inl (x i) + TrivSqZeroExt.inr (w i)) j).snd := by
  have h1 : HasFDerivAt (F ℝ) (fderiv ℝ (F ℝ) x) ((fun s : ℝ => x + s • w) 0) := by
    simpa using (hdiff x).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
  have h3 := h1.comp_hasDerivAt (0:ℝ) h2
  have h4 : (fderiv ℝ (F ℝ) x w) j = deriv (fun s : ℝ => F ℝ (x + s • w) j) 0 :=
    ((hasDerivAt_pi.1 h3) j).deriv.symm
  rw [h4]
  let yP : Fin n → Polynomial ℝ := fun i =>
    Polynomial.C (x i) + Polynomial.C (w i) * Polynomial.X
  have h5 : ∀ s : ℝ, F ℝ (x + s • w) j = (F (Polynomial ℝ) yP j).eval s := by
    intro s
    have := hnat (Polynomial ℝ) ℝ (Polynomial.aeval s) yP j
    simp only [Polynomial.coe_aeval_eq_eval] at this
    rw [this]
    congr 1
    funext i
    simp only [yP, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h6 : deriv (fun s : ℝ => F ℝ (x + s • w) j) 0 =
      (Polynomial.derivative (F (Polynomial ℝ) yP j)).eval 0 := by
    simp_rw [h5]
    exact Polynomial.deriv _
  rw [h6, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, ← snd_aeval_eps]
  have := hnat (Polynomial ℝ) (DualNumber ℝ) (Polynomial.aeval (DualNumber.eps : DualNumber ℝ))
    yP j
  rw [this]
  have hy : (fun i => Polynomial.aeval (DualNumber.eps : DualNumber ℝ) (yP i)) =
      fun i => TrivSqZeroExt.inl (x i) + TrivSqZeroExt.inr (w i) := by
    funext i
    simp only [yP, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [TrivSqZeroExt.algebraMap_eq_inl]
    exact inl_add_inl_mul_eps _ _
  rw [hy]
  simp

end

end GHUX.Spectral.Peso
