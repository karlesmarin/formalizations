/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.CondicionHolder
public import Formalizations.Physics.GHUX.CondicionMasses

/-!
# `O(m²)` when varying only `m` from `m = 0` (GHU X, T7, H3)

The coefficients `data k` are affine in `m²` (`data_affine`), hence they differ by `O(m²)`
(`data_diff_le`); `masses_perturb` passes from there to the masses; for large `m` (outside the
regime `ε ≤ ε₁`) `masses ≤ 25000` suffices.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open Finset

namespace GHUX.Condicion
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

theorem data_affine (p : Parameters) (m : ℝ) (k : ℕ) :
    ({ p with m := m } : Parameters).data k =
      ({ p with m := 0 } : Parameters).data k +
        m ^ 2 * (({ p with m := 1 } : Parameters).data k - ({ p with m := 0 } : Parameters).data k) := by
  rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|_|k
  all_goals
    (simp only [Parameters.data, Parameters.raw, Parameters.center, Parameters.D, Parameters.F,
        Parameters.I, Parameters.N, Parameters.P, Parameters.Q, Parameters.R, Parameters.A,
        Parameters.h, Parameters.s, Parameters.v]; ring)

theorem data_diff_le (p₀ : Parameters) (hm : p₀.m = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℝ) (k : ℕ), k ≤ 13 →
      |({ p₀ with m := m } : Parameters).data k - p₀.data k| ≤ C * m ^ 2 := by
  have h0 : ({ p₀ with m := 0 } : Parameters) = p₀ := by
    cases p₀; simp_all
  refine ⟨∑ k ∈ range 14, |({ p₀ with m := 1 } : Parameters).data k - p₀.data k|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun m k hk => ?_⟩
  rw [data_affine, h0]
  have h1 : |p₀.data k + m ^ 2 * (({ p₀ with m := 1 } : Parameters).data k - p₀.data k) - p₀.data k|
      = m ^ 2 * |({ p₀ with m := 1 } : Parameters).data k - p₀.data k| := by
    rw [show p₀.data k + m ^ 2 * (({ p₀ with m := 1 } : Parameters).data k - p₀.data k) - p₀.data k
      = m ^ 2 * (({ p₀ with m := 1 } : Parameters).data k - p₀.data k) by ring, abs_mul,
      abs_of_nonneg (sq_nonneg m)]
  rw [h1, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun k => |({ p₀ with m := 1 } : Parameters).data k - p₀.data k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))) (sq_nonneg m)

/-- Hölder 1/2 in `m`, the exponent is the best: varying only `m` from `m = 0` moves the masses
by `O(m²)`. For every point `p₀` of the box with `m = 0` there exists `C` with
`‖masses(p₀ with m) - masses(p₀)‖ ≤ C m²` for `m ∈ [0, 1/25]`. (`s > 0` is not needed.) -/
theorem holder_mass_quadratic (p₀ : Parameters) (hp : Box p₀) (hm : p₀.m = 0) :
    ∃ C : ℝ, ∀ m : ℝ, m ∈ Set.Icc (0:ℝ) (1/25) →
      ‖massVec { p₀ with m := m } - massVec p₀‖ ≤ C * m ^ 2 := by
  obtain ⟨ε₁, hε₁, K, hK, HP⟩ := masses_perturb
  obtain ⟨C₁, hC₁, HD⟩ := data_diff_le p₀ hm
  refine ⟨K * C₁ + 25000 * C₁ / ε₁, fun m hm' => ?_⟩
  have hbox : Box ({ p₀ with m := m } : Parameters) :=
    ⟨hp.f, hp.t, hp.q, hp.r, hm', hp.a, hp.b⟩
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  by_cases hsmall : C₁ * m ^ 2 ≤ ε₁
  · have := HP p₀ { p₀ with m := m } hp hbox (C₁ * m ^ 2) (by positivity) hsmall
      (fun k hk => HD m k hk)
    calc ‖massVec { p₀ with m := m } - massVec p₀‖ ≤ K * (C₁ * m ^ 2) := this
      _ ≤ (K * C₁ + 25000 * C₁ / ε₁) * m ^ 2 := by
        have : 0 ≤ 25000 * C₁ / ε₁ * m ^ 2 := by positivity
        nlinarith
  · push Not at hsmall
    have hb : ‖massVec { p₀ with m := m } - massVec p₀‖ ≤ 25000 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
      have h1 := mass_bounds hbox i
      have h2 := mass_bounds hp i
      simp only [Pi.sub_apply, massVec, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc ‖massVec { p₀ with m := m } - massVec p₀‖ ≤ 25000 := hb
      _ ≤ 25000 * (C₁ * m ^ 2 / ε₁) := by
        have : 1 ≤ C₁ * m ^ 2 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith
        nlinarith
      _ ≤ (K * C₁ + 25000 * C₁ / ε₁) * m ^ 2 := by
        have : 0 ≤ K * C₁ * m ^ 2 := by positivity
        have e : 25000 * (C₁ * m ^ 2 / ε₁) = 25000 * C₁ / ε₁ * m ^ 2 := by ring
        nlinarith

end

end GHUX.Condicion
