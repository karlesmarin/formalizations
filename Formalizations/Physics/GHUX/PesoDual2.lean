/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoNewtonR
public import Formalizations.Physics.GHUX.PesoDefs

public import Formalizations.Physics.GHUX.PesoDual1

/-!
# `th:peso` (2), link with `Parameters` (GHU X, T8)

The real data `Parameters.data` up to order 9 coincide with the dual data `dataR` evaluated at the real part.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters (powerSum Za)

noncomputable section

theorem dataR_real (p : Parameters) (k : ℕ) (hk : k ≤ 9) :
    p.data k = dataR p.f p.t p.q p.r (p.m ^ 2) (p.a + p.b) (p.a * p.b) p.b k := by
  interval_cases k <;>
  simp [Parameters.data, Parameters.raw, Parameters.center, dataR, rawR, cR, DR, FR, IR, AR, k16,
    Parameters.A, Parameters.h, Parameters.D, Parameters.F, Parameters.I, Parameters.s,
    Parameters.v, Parameters.Q, Parameters.R, Parameters.N, Parameters.P]

theorem TnR_congr {R : Type*} [CommRing R] [Algebra ℝ R] (d d' : ℕ → R) (k : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ k → d j = d' j) : TnR d k = TnR d' k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [TnR]
    | succ n =>
      rw [TnR, TnR]
      rw [h (n + 1) (by omega) le_rfl]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (i + 1) (by omega) (fun j hj1 hj2 => h j hj1 (by omega)),
        h (n - i) (by omega) (by omega)]

theorem powerSum_eq_Tn (p : Parameters) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 9) :
    powerSum p k = TnR (fun j => p.data j) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => omega
    | succ n =>
      have hn := newton_re p n (by omega)
      rw [TnR]
      have hs : ∑ i : Fin n, TnR (fun j => p.data j) (i + 1) * p.data (n - i)
          = ∑ i ∈ Finset.range n, powerSum p (i + 1) * p.data (n - i) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => powerSum p (i + 1) * p.data (n - i)) n]
        apply Finset.sum_congr rfl
        intro i _
        rw [ih (i + 1) (by omega) (by omega) (by omega)]
      rw [hs]
      linarith

end

end GHUX.Spectral.Peso
