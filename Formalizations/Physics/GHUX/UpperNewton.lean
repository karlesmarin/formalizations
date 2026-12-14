/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.UpperRate

/-!
# T7. From the ordered masses to the thirteen coefficients

The Newton identity is written again for the physical matrix with the oriented power sums. The
induction gives a uniform Lipschitz bound, without dividing by a mass or requiring a simple
spectrum.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion.Upper
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

open Finset

theorem mass_rate (i : Fin 13) : Rate 0 (fun p => p.masses i) := by
  refine ⟨⟨25000,by norm_num,fun p hp => ?_⟩,1,by norm_num,fun e p q _ => ?_⟩
  · have h := mass_bounds hp.box i
    rw [abs_of_nonneg h.1]; exact h.2
  · simpa only [cost,pow_zero,one_mul,Pi.sub_apply,Real.norm_eq_abs,massVec] using
      norm_le_pi_norm (massVec p - massVec q) i

theorem power_rate (n : ℕ) : Rate 0 (fun p => signedSum p.masses n) := by
  apply Rate.sum univ (fun i (p : Parameters) => (orient i * p.masses i)^n)
  exact fun i _ => ((Rate.const 0 (orient i)).mul (mass_rate i)).pow n

theorem read_newton (p : Parameters) (n : ℕ) (hn : n+1 ≤ 13) :
    p.data (n+1)*((n:ℝ)+1) =
      -(∑ i ∈ range n, signedSum p.masses (i+1) * p.data (n-i)) -
      signedSum p.masses (n+1) := by
  apply Complex.ofReal_injective
  push_cast
  rw [← p.data_coeff hn, newton, p.power]
  congr 2
  refine sum_congr rfl ?_
  intro i _
  rw [p.power,p.data_coeff (by omega : n-i ≤ 13)]

theorem data_rate (n : ℕ) (hn : n ≤ 13) : Rate 0 (fun p => p.data n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      apply (Rate.const 0 1).congr
      intro p _
      simp [data,raw,center]
    | succ n =>
      have h := Rate.sum (range n)
        (fun i (p : Parameters) => signedSum p.masses (i+1) * p.data (n-i))
        (fun i _ => (power_rate (i+1)).mul (ih (n-i) (by omega) (by omega)))
      apply ((h.neg.sub (power_rate (n+1))).mul (Rate.const 0 (((n:ℝ)+1)⁻¹))).congr
      intro p _
      rw [← read_newton p n hn, mul_inv_cancel_right₀ (by positivity)]

end
end GHUX.Condicion.Upper
