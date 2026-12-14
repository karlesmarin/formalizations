/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FarRolle
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Divided differences without minimal separation

The coefficient of the Lagrange interpolant is a derivative evaluated in the interval, divided by
the corresponding factorial. A uniform control is deduced even for nodes arbitrarily close.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Far

open Set Polynomial
open scoped ContDiff

theorem polyDeriv (p : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n p.eval = (Polynomial.derivative^[n] p).eval := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have e : deriv p.eval = p.derivative.eval := by
      funext x
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using p.deriv_aeval (x := x)
    rw [e,ih]

theorem topDeriv (p : Polynomial ℝ) {n : ℕ} (hn : p.natDegree ≤ n) (x : ℝ) :
    iteratedDeriv n p.eval x = (n.factorial : ℝ)*p.coeff n := by
  rw [polyDeriv]
  have e : (Polynomial.derivative^[n] p) = C ((n.factorial : ℝ)*p.coeff n) := by
    ext k
    rw [coeff_iterate_derivative]
    cases k with
    | zero => simp [Nat.descFactorial_self, nsmul_eq_mul]
    | succ k =>
      rw [coeff_C, ite_eq_right (Nat.succ_ne_zero _), coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  simp only [e, eval_C]

noncomputable def interpolateAt {n : ℕ} (x : Fin (n+1) → ℝ) (f : ℝ → ℝ) :=
  Lagrange.interpolate Finset.univ x (f ∘ x)

theorem meanCoefficient {l h : ℝ} {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (x : Fin (n+1) → ℝ) (ordered : StrictMono x) (bounds : ∀ i, x i ∈ Icc l h) :
    ∃ t ∈ Icc l h, iteratedDeriv n f t =
      (n.factorial : ℝ)*(interpolateAt x f).coeff n := by
  let p := interpolateAt x f
  have hp : ContDiff ℝ n p.eval := by
    have he : (fun t : ℝ => Polynomial.aeval t p) = p.eval := by
      funext t
      simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
    rw [← he]
    exact p.contDiff_aeval n
  have inj : Set.InjOn x (↑(Finset.univ : Finset (Fin (n+1)))) := ordered.injective.injOn
  have hn : p.natDegree ≤ n := by
    apply natDegree_le_of_degree_le
    simpa [p,interpolateAt] using (Lagrange.degree_interpolate_le (r := f ∘ x) inj)
  have he (i : Fin (n+1)) : (fun t => f t - p.eval t) (x i) = 0 := by
    apply sub_eq_zero.mpr
    exact (Lagrange.eval_interpolate_at_node (r := f ∘ x) inj (Finset.mem_univ _)).symm
  obtain ⟨t,ht,eq⟩ := repeated n
    (fun k hk => ((hf.sub hp).continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousOn)
    x ordered bounds he
  rw [iteratedDeriv_fun_sub hf.contDiffAt hp.contDiffAt, topDeriv p hn, sub_eq_zero] at eq
  exact ⟨t,ht,eq⟩

end GHUX.Far
