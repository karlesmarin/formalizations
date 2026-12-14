/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.MuestrasAbstract

/-!
# Lower bound under dilation and design constants (GHU X, T12)

* `taylor_bound`: if `f` has vanishing derivatives of order `< n` at `0` and `|f^{(n)}| ≤ B` on
  `[0,r]`, then `|f x| ≤ B x^n` on `[0,r]` (induction with the mean value theorem).
* `lower_of_seven_equal`: a pair `p, q` with `cost p q > 0` and the first seven moments equal
  forces `amin^8 ≤ Λ ρ` for any valid constant `Λ` of the inverse with eight windows with lower
  endpoints `≥ amin` (the paper: «The two branches of Appendix ... with identical first seven
  moments give differences `O(L^{-8})`»).
* `design_constants`: the reciprocal separation and the lower bound of `1/b` of a finite design.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open MeasureTheory Set Finset GHUX.Far
open scoped ContDiff

theorem taylor_bound : ∀ (n : ℕ) {f : ℝ → ℝ}, ContDiff ℝ n f → ∀ {B r : ℝ},
    (∀ k < n, iteratedDeriv k f 0 = 0) →
    (∀ t ∈ Icc 0 r, |iteratedDeriv n f t| ≤ B) →
    ∀ x ∈ Icc 0 r, |f x| ≤ B * x ^ n := by
  intro n
  induction n with
  | zero =>
    intro f _ B r _ hb x hx
    simpa using hb x hx
  | succ n ih =>
    intro f hf B r hz hb x hx
    have hd : ContDiff ℝ n (deriv f) := by
      have := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (n : ℕ∞ω)) (f := f)).mp
        (by exact_mod_cast hf)
      exact this.2.2
    have hf' : ∀ t ∈ Icc 0 r, |deriv f t| ≤ B * t ^ n := by
      intro t ht
      refine ih hd ?_ ?_ t ht
      · intro k hk
        rw [← iteratedDeriv_succ']
        exact hz (k + 1) (by omega)
      · intro u hu
        rw [← iteratedDeriv_succ']
        exact hb u hu
    have f0 : f 0 = 0 := by simpa using hz 0 (by omega)
    have hB : 0 ≤ B := by
      have := hb 0 ⟨le_rfl, hx.1.trans hx.2⟩
      exact (abs_nonneg _).trans this
    rcases hx.1.eq_or_lt with h0 | hpos
    · subst h0; simp [f0]
    · have hc : ContinuousOn f (Icc 0 x) := hf.continuous.continuousOn
      have hdf : DifferentiableOn ℝ f (Ioo 0 x) :=
        (hf.differentiable (by exact_mod_cast Nat.succ_ne_zero n)).differentiableOn
      obtain ⟨ξ, hξ, e⟩ := exists_deriv_eq_slope f hpos hc hdf
      have hξ' : ξ ∈ Icc 0 r := ⟨hξ.1.le, hξ.2.le.trans hx.2⟩
      have h1 := hf' ξ hξ'
      rw [e, sub_zero, f0, sub_zero, abs_div, abs_of_pos hpos] at h1
      have h2 : |f x| ≤ B * ξ ^ n * x := (div_le_iff₀ hpos).mp h1
      calc |f x| ≤ B * ξ ^ n * x := h2
        _ ≤ B * x ^ n * x := by
            apply mul_le_mul_of_nonneg_right _ hpos.le
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ.1.le hξ.2.le n) hB
        _ = B * x ^ (n + 1) := by ring

theorem exists_pos_lower {ι : Type*} [Finite ι] (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ m > 0, ∀ i, m ≤ c i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
  · obtain ⟨i0, hi0⟩ := Finite.exists_min c
    exact ⟨c i0, hc i0, hi0⟩

/-- Constants of a design: lower bound of `1/b` and reciprocal separation of the windows. -/
theorem design_constants {n : ℕ} {S₀ : ℝ} (hS : 0 < S₀) (D : Design n S₀) :
    ∃ xlo g : ℝ, 0 < xlo ∧ 0 < g ∧ (∀ i, xlo ≤ 1 / (D.win i).hi) ∧
      ∀ i j, i < j → g ≤ 1 / (D.win i).hi - 1 / (D.win j).lo := by
  have apos : ∀ i, 0 < (D.win i).lo := fun i => hS.trans (D.above i)
  have bpos : ∀ i, 0 < (D.win i).hi := fun i => (apos i).trans_le (D.win i).le
  obtain ⟨xlo, hx, hxl⟩ := exists_pos_lower (fun i : Fin n => 1 / (D.win i).hi)
    (fun i => one_div_pos.mpr (bpos i))
  obtain ⟨g, hg, hgl⟩ := exists_pos_lower
    (fun pr : {pr : Fin n × Fin n // pr.1 < pr.2} =>
      1 / (D.win pr.1.1).hi - 1 / (D.win pr.1.2).lo)
    (fun pr => sub_pos.mpr (one_div_lt_one_div_of_lt (bpos _) (D.disjoint _ _ pr.2)))
  exact ⟨xlo, g, hx, hg, hxl, fun i j hij => hgl ⟨(i, j), hij⟩⟩

/-- Effective points of the windows: the difference of two readings is the pointwise difference of
`K` at some point `s ∈ [a i, b i]` (`Far.difference`). -/
theorem eff_points {T : Type*} {G K : T → ℝ → ℝ} {r₀ : ℝ} {n : ℕ}
    (smooth : ∀ p, ContDiff ℝ 8 (G p))
    (link : ∀ p s, 1 / r₀ ≤ s → K p s = (1 / s) * G p (1 / s))
    (a b : Fin n → ℝ) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hab : ∀ i, a i ≤ b i) (hlow : ∀ i, 1 / r₀ ≤ a i) (apos : ∀ i, 0 < a i)
    (hsupp : ∀ i, ∀ᵐ s ∂μ i, s ∈ Icc (a i) (b i)) (p q : T) (i : Fin n) :
    ∃ s ∈ Icc (a i) (b i),
      K p s - K q s = (∫ s, K p s ∂μ i) - ∫ s, K q s ∂μ i := by
  have cont : ∀ r : T, ContinuousOn (K r) (Icc (a i) (b i)) := by
    intro r
    have hne : ∀ s ∈ Icc (a i) (b i), s ≠ 0 := fun s hs => ((apos i).trans_le hs.1).ne'
    have h2 : ContinuousOn (fun s : ℝ => 1 / s) (Icc (a i) (b i)) :=
      continuousOn_const.div continuousOn_id hne
    have h1 : ContinuousOn (fun s : ℝ => (1 / s) * G r (1 / s)) (Icc (a i) (b i)) :=
      h2.mul ((smooth r).continuous.comp_continuousOn h2)
    exact h1.congr (fun s hs => link r s ((hlow i).trans hs.1))
  have integ : ∀ r : T, Integrable (K r) (μ i) := by
    intro r
    have h := ContinuousOn.integrableOn_compact (μ := μ i) isCompact_Icc (cont r)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (hsupp i)] at h
  exact Far.difference (hab i) (hsupp i) (cont p) (cont q) (integ p) (integ q)

theorem lower_of_seven_equal
    {T : Type*} {G K : T → ℝ → ℝ} {cost : T → T → ℝ} {C ρ r₀ : ℝ}
    (A : Analytic G K cost C ρ r₀) {amin : ℝ} (hamin : 0 < amin) (hS1 : 1 / r₀ ≤ amin)
    (a b : Fin 8 → ℝ) (μ : Fin 8 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hab : ∀ i, a i ≤ b i) (ha : ∀ i, amin ≤ a i)
    (hsupp : ∀ i, ∀ᵐ s ∂μ i, s ∈ Icc (a i) (b i))
    {p q : T} (hd : 0 < cost p q)
    (hzero : ∀ k < 7, iteratedDeriv k (fun x => G p x - G q x) 0 = 0)
    {Λ : ℝ} (hΛ : cost p q ≤ Λ * ‖fun i => (∫ s, K p s ∂μ i) - ∫ s, K q s ∂μ i‖) :
    amin ^ 8 ≤ Λ * ρ := by
  have hr0 := A.r₀_pos
  have apos : ∀ i, 0 < a i := fun i => hamin.trans_le (ha i)
  set d := cost p q with hdd
  set e : ℝ := ‖fun i => (∫ s, K p s ∂μ i) - ∫ s, K q s ∂μ i‖ with he
  have hr : 1 / amin ≤ r₀ := by
    rw [div_le_iff₀ hamin]
    have := (div_le_iff₀ hr0).mp (show 1 / r₀ ≤ amin from hS1)
    linarith
  have hf7 : ContDiff ℝ 7 (fun x => G p x - G q x) :=
    ((A.smooth p).sub (A.smooth q)).of_le (by norm_num)
  have hbound : ∀ i, |(∫ s, K p s ∂μ i) - ∫ s, K q s ∂μ i| ≤ ρ * d * (1 / amin) ^ 8 := by
    intro i
    obtain ⟨s, hs, hsd⟩ := eff_points A.smooth A.link a b μ hab
      (fun i => hS1.trans (ha i)) apos hsupp p q i
    have hspos : 0 < s := (apos i).trans_le hs.1
    have hsge : amin ≤ s := (ha i).trans hs.1
    have hx0 : 0 < 1 / s := one_div_pos.mpr hspos
    have hx1 : 1 / s ≤ 1 / amin := one_div_le_one_div_of_le hamin hsge
    have htay := taylor_bound 7 hf7 (B := ρ * d) (r := r₀)
      hzero (fun t ht => A.deriv_bound p q ⟨6, by norm_num⟩ t ht) (1 / s)
      ⟨hx0.le, hx1.trans hr⟩
    have hlink : K p s - K q s =
        (1 / s) * (G p (1 / s) - G q (1 / s)) := by
      rw [A.link p s (hS1.trans hsge), A.link q s (hS1.trans hsge)]; ring
    rw [← hsd, hlink, abs_mul, abs_of_pos hx0]
    have hρd : 0 ≤ ρ * d := mul_nonneg A.ρ_nonneg hd.le
    calc 1 / s * |G p (1 / s) - G q (1 / s)|
        ≤ 1 / s * (ρ * d * (1 / s) ^ 7) :=
          mul_le_mul_of_nonneg_left htay hx0.le
      _ = ρ * d * (1 / s) ^ 8 := by ring
      _ ≤ ρ * d * (1 / amin) ^ 8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx1 8) hρd
  have he_le : e ≤ ρ * d * (1 / amin) ^ 8 := by
    refine (pi_norm_le_iff_of_nonneg (by have := A.ρ_nonneg; positivity)).mpr ?_
    intro i
    simpa [Real.norm_eq_abs] using hbound i
  have he0 : 0 ≤ e := norm_nonneg _
  have hΛpos : 0 < Λ := by
    rcases lt_or_ge 0 Λ with h | h
    · exact h
    · have := mul_nonpos_of_nonpos_of_nonneg h he0
      linarith
  have h1 : d ≤ Λ * (ρ * d * (1 / amin) ^ 8) :=
    hΛ.trans (mul_le_mul_of_nonneg_left he_le hΛpos.le)
  have h2 : 1 ≤ Λ * ρ * (1 / amin) ^ 8 := by
    have : d * 1 ≤ d * (Λ * ρ * (1 / amin) ^ 8) := by nlinarith [h1]
    exact le_of_mul_le_mul_left this hd
  have hpow : 0 < amin ^ 8 := pow_pos hamin 8
  rw [one_div, inv_pow] at h2
  rw [← div_eq_mul_inv, le_div_iff₀ hpow] at h2
  linarith

end GHUX.Muestras
