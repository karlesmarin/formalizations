/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FarMean
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Repeated Rolle for divided differences

If a function and its interpolant coincide at n+1 distinct nodes, some derivative of order n
coincides in the interval. The argument uses Rolle between consecutive nodes, without a bound for
their separation.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Far

open Set

theorem repeated {l h : ℝ} (n : ℕ) {f : ℝ → ℝ}
    (cont : ∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Icc l h))
    (x : Fin (n+1) → ℝ) (ordered : StrictMono x) (bounds : ∀ i, x i ∈ Icc l h)
    (zeros : ∀ i, f (x i) = 0) : ∃ t ∈ Icc l h, iteratedDeriv n f t = 0 := by
  induction n generalizing f with
  | zero => exact ⟨x 0,bounds 0,by simpa using zeros 0⟩
  | succ n ih =>
    have step (i : Fin (n+1)) :
        ∃ y ∈ Ioo (x i.castSucc) (x i.succ), deriv f y = 0 := by
      have e : i.castSucc < i.succ := by exact Fin.castSucc_lt_succ
      apply exists_deriv_eq_zero (ordered e)
      · have cf : ContinuousOn f (Icc l h) := by simpa using cont 0 (Nat.zero_le _)
        exact cf.mono (Icc_subset_Icc (bounds _).1 (bounds _).2)
      · rw [zeros,zeros]
    choose y hy zero using step
    have order : StrictMono y := by
      intro i j ij
      have edge : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        exact ij
      exact (hy i).2.trans_le ((ordered.monotone edge).trans (hy j).1.le)
    have inside (i : Fin (n+1)) : y i ∈ Icc l h :=
      ⟨(bounds _).1.trans (hy i).1.le, (hy i).2.le.trans (bounds _).2⟩
    have c : ∀ k ≤ n, ContinuousOn (iteratedDeriv k (deriv f)) (Icc l h) := by
      intro k hk
      rw [← iteratedDeriv_succ']
      exact cont (k+1) (Nat.succ_le_succ hk)
    simpa only [iteratedDeriv_succ'] using ih c y order inside zero

end GHUX.Far
