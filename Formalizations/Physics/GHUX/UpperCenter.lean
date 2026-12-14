/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.UpperScale

/-!
# T7. Change of scale and origin up to order eleven

The translation of the coefficients is inverted without resorting to intermediate spectral
values. The triangular change and the division by the powers of f preserve the first-order
estimate.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion.Upper
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

set_option maxHeartbeats 1400000 in
theorem undo (p : Parameters) (n : ℕ) (hn : n ≤ 11) :
    raw (-p.A) (raw p.A p.center) n = p.center n := by
  interval_cases n <;> simp only [raw] <;> ring

theorem inv_f : Rate 1 (fun p => p.f⁻¹) := by
  have hb : Bd (fun p => p.f⁻¹) := by
    refine ⟨1,by norm_num,fun p hp => ?_⟩
    rw [abs_of_pos (inv_pos.mpr hp.box.fpos)]
    exact inv_le_one_of_one_le₀ (by linarith [hp.box.f.1])
  exact (Rate.const 1 1).recover rate_f hb (fun _ hp => (mul_inv_cancel₀ hp.box.fpos.ne').symm)
    (by norm_num : (0:ℝ) < 500) (fun _ hp => hp.box.f.1)

theorem rate_raw (n : ℕ) (hn : n ≤ 11) :
    Rate 1 (fun p => raw p.A p.center n) := by
  apply ((data1 n (by omega)).mul (inv_f.pow n)).congr
  intro p hp
  rw [data,mul_right_comm,← mul_pow,mul_inv_cancel₀ hp.box.fpos.ne',one_pow,one_mul]

set_option maxHeartbeats 2000000 in
theorem translate_rate (a : Obs) (c : Parameters → ℕ → ℝ)
    (ha : Rate 1 a) (hc : ∀ i ≤ 11, Rate 1 (fun p => c p i)) (n : ℕ) (hn : n ≤ 11) :
    Rate 1 (fun p => raw (a p) (c p) n) := by
  interval_cases n <;> simp only [raw]
  all_goals
    repeat' first
      | exact ha
      | exact hc _ (by decide)
      | apply Rate.const
      | apply Rate.pow
      | apply Rate.mul
      | apply Rate.add
      | apply Rate.neg

theorem rate_center (n : ℕ) (hn : n ≤ 11) : Rate 1 (fun p => p.center n) :=
  (translate_rate _ _ rate_A.neg rate_raw n hn).congr (fun p _ => undo p n hn)

end
end GHUX.Condicion.Upper
