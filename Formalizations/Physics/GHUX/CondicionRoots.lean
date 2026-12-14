/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.RootPerturbation
public import Formalizations.Physics.GHUX.SpectralExact

/-!
# Physical characteristic polynomial and its roots (GHU X, T7)

`physPoly p = Σ_k data k · X^(13-k)` is the characteristic polynomial of the physical matrix;
its roots are `f · levels j`. It is proved:

* `physPoly_eval_levels`: `f · levels j` is a root;
* `levels_eq_of_roots`: a strictly decreasing family of roots is that of the levels;
* `physPoly_eq_prod`: factorization `∏ (X - C (f · levels j))`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open Polynomial Finset

namespace GHUX.Condicion
open GHUX.Spectral GHUX.Spectral.Parameters GHUX.RingMatrix
noncomputable section

/-- Physical characteristic polynomial `Σ_k data k X^(13-k)`. -/
def physPoly (p : Parameters) : ℝ[X] :=
  ∑ k ∈ range 14, monomial (13 - k) (p.data k)

/-- Characteristic polynomial in units of `f`: `Σ_k raw k X^(13-k)`. -/
def uPoly (p : Parameters) : ℝ[X] :=
  ∑ k ∈ range 14, monomial (13 - k) (raw p.A p.center k)

theorem physPoly_eval_mul (p : Parameters) (y : ℝ) :
    (physPoly p).eval (p.f * y) = p.f ^ 13 * (uPoly p).eval y := by
  simp only [physPoly, uPoly, eval_finsetSum, eval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 13 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have : p.f ^ 13 = p.f ^ k * p.f ^ (13 - k) := by
    rw [← pow_add]; congr 1; omega
  rw [Parameters.data, mul_pow, this]; ring

theorem uPoly_eval_levels (p : Parameters) (j : Fin 13) :
    (uPoly p).eval (p.levels j) = 0 := by
  have h := Weyl.gram_eigen p.hermitian (by simp : Fintype.card Site = 13) j
  rw [Parameters.centered] at h
  have h2 := eval_poly p.A p.center (p.levels j : ℂ)
  have h' : emit p.A p.center (p.levels j : ℂ) = 0 := h
  rw [← h2] at h'
  have : (((uPoly p).eval (p.levels j) : ℝ) : ℂ) = (poly p.A p.center).eval (p.levels j : ℂ) := by
    simp only [uPoly, poly, eval_finsetSum, eval_monomial, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow]
  rw [h'] at this
  exact_mod_cast this

theorem uPoly_map (p : Parameters) :
    (uPoly p).map (algebraMap ℝ ℂ) = poly p.A p.center := by
  simp [uPoly, poly, Polynomial.map_sum]

theorem uPoly_monic (p : Parameters) : (uPoly p).Monic := by
  refine (Polynomial.monic_map_iff (f := algebraMap ℝ ℂ)).mp ?_
  rw [uPoly_map, ← Parameters.charpoly_poly]
  exact Matrix.charpoly_monic _

theorem uPoly_natDegree (p : Parameters) : (uPoly p).natDegree = 13 := by
  have h := congrArg Polynomial.natDegree (uPoly_map p)
  rw [natDegree_map, ← Parameters.charpoly_poly, Matrix.charpoly_natDegree_eq_dim] at h
  simpa using h

theorem data_zero (p : Parameters) : p.data 0 = 1 := by
  simp [Parameters.data, raw, Parameters.center]

theorem physPoly_coeff (p : Parameters) {i : ℕ} (hi : i ≤ 13) :
    (physPoly p).coeff i = p.data (13 - i) := by
  rw [physPoly, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single (13 - i)]
  · have h13 : 13 - (13 - i) = i := by omega
    simp [h13]
  · intro k hk hne
    have := Finset.mem_range.mp hk
    simp only [ite_eq_right_iff]
    intro h
    omega
  · intro h; exfalso; apply h; simp; omega

theorem physPoly_natDegree_le (p : Parameters) : (physPoly p).natDegree ≤ 13 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  exact (natDegree_monomial_le _).trans (by omega)

theorem physPoly_monic (p : Parameters) : (physPoly p).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one 13 (physPoly_natDegree_le p) ?_
  rw [physPoly_coeff p le_rfl]; simpa using data_zero p

theorem physPoly_natDegree (p : Parameters) : (physPoly p).natDegree = 13 :=
  natDegree_eq_of_le_of_coeff_ne_zero (physPoly_natDegree_le p)
    (by rw [physPoly_coeff p le_rfl]; simp [data_zero])

theorem levels_strictAnti {p : Parameters} (hp : Box p) : StrictAnti p.levels := by
  rw [Fin.strictAnti_iff_succ_lt]
  intro i
  have := GHUX.Spectral.Gap.signed_gap hp i
  linarith

theorem physPoly_eval_root (p : Parameters) (j : Fin 13) :
    (physPoly p).eval (p.f * p.levels j) = 0 := by
  rw [physPoly_eval_mul, uPoly_eval_levels, mul_zero]

theorem physPoly_eq_prod {p : Parameters} (hp : Box p) :
    physPoly p = ∏ j : Fin 13, (X - C (p.f * p.levels j)) := by
  have hf := hp.fpos
  have hinj : Function.Injective fun j => p.f * p.levels j :=
    fun a b h => (levels_strictAnti hp).injective (mul_left_cancel₀ hf.ne' h)
  have hne : physPoly p ≠ 0 := (physPoly_monic p).ne_zero
  have hle : (Finset.univ.val.map fun j => p.f * p.levels j) ≤ (physPoly p).roots := by
    rw [Multiset.le_iff_subset ((Finset.univ.nodup).map hinj)]
    intro a ha
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp ha
    exact (mem_roots hne).mpr (physPoly_eval_root p j)
  have hdvd := (Multiset.prod_X_sub_C_dvd_iff_le_roots hne _).2 hle
  rw [Finset.prod_eq_multiset_prod]
  have hmap : (Finset.univ.val.map fun j : Fin 13 => (X - C (p.f * p.levels j) : ℝ[X])) =
      (Finset.univ.val.map fun j => p.f * p.levels j).map (fun a => X - C a) := by
    rw [Multiset.map_map]; rfl
  rw [hmap]
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_multiset_prod_of_monic _ _ ?_) (physPoly_monic p) hdvd ?_
  · intro a _; exact monic_X_sub_C a
  · rw [natDegree_multiset_prod_X_sub_C_eq_card, physPoly_natDegree]; simp

theorem levels_sep {p : Parameters} (hp : Box p) {a b : Fin 13} (h : a < b) :
    4 / 5000 < p.levels a - p.levels b := by
  have ha : a.val < 12 := by have := b.isLt; have := Fin.lt_def.mp h; omega
  have h1 := GHUX.Spectral.Gap.signed_gap hp ⟨a.val, ha⟩
  have h2 : p.levels b ≤ p.levels (Fin.succ (⟨a.val, ha⟩ : Fin 12)) :=
    (levels_strictAnti hp).antitone (by rw [Fin.le_def]; simp; have := Fin.lt_def.mp h; omega)
  have h3 : (Fin.castSucc (⟨a.val, ha⟩ : Fin 12)) = a := Fin.ext rfl
  rw [h3] at h1
  linarith

theorem poly_eval_ofReal (p : Parameters) (z : ℝ) :
    (poly p.A p.center).eval (z : ℂ) = (((uPoly p).eval z : ℝ) : ℂ) := by
  simp only [uPoly, poly, eval_finsetSum, eval_monomial, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]

theorem levels_eq_of_roots (p : Parameters) (z : Fin 13 → ℝ) (hz : StrictAnti z)
    (hv : ∀ j, (uPoly p).eval (z j) = 0) : p.levels = z := by
  apply Weyl.recognize p.hermitian (by simp : Fintype.card Site = 13) z hz
  intro j
  rw [Parameters.charpoly_poly, poly_eval_ofReal, hv j]
  simp

end

end GHUX.Condicion
