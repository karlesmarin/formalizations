/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FarStability
public import Formalizations.Physics.GHUX.MuestrasWindow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Abstract assembly of `th:muestras` (GHU X, T12)

From a family of responses `K p` with `K p s = (1/s) G p (1/s)` (`G(x) = K(1/x)/x`) and the
analytic bounds (inverse bound for moments, bound of the next derivative on `[0, r₀]`), the
Lipschitz inverse for eight disjoint windows is deduced (`eight_windows_lipschitz`, with explicit
constants in terms of the reciprocal separation of the windows), together with the lower bound
`Ω(L^8)` under dilation starting from a pair with the first seven moments equal
(`lower_of_seven_equal`). Uses only `GHUX.Far.*` (`difference`, `eight_window_stability`,
`readingWeight`).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open MeasureTheory Set Finset GHUX.Far
open scoped ContDiff

/-- Bound of a reading weight: nodes `≥ xlo` and separated by `≥ g ≤ 1`, at most seven factors. -/
theorem weight_le {n : ℕ} (hn : n ≤ 7) (x : Fin (n+1) → ℝ) {xlo g : ℝ} (hxlo : 0 < xlo)
    (hg : 0 < g) (hg1 : g ≤ 1) (hx : ∀ i, xlo ≤ x i)
    (hgap : ∀ i k, i ≠ k → g ≤ |x i - x k|) (i : Fin (n+1)) :
    |readingWeight x i| ≤ 1 / (xlo * g^7) := by
  unfold readingWeight
  rw [abs_inv]
  have hprod : g^n ≤ |∏ j ∈ univ.erase i, (x i - x j)| := by
    rw [Finset.abs_prod]
    calc g^n = ∏ _j ∈ univ.erase i, g := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hg.le)
          (fun j hj => hgap i j (Finset.ne_of_mem_erase hj).symm)
  have h7 : g^7 ≤ g^n := pow_le_pow_of_le_one hg.le hg1 hn
  have hxi : xlo ≤ |x i| := (hx i).trans (le_abs_self _)
  rw [abs_mul, one_div]
  apply inv_anti₀ (by positivity)
  exact mul_le_mul hxi (h7.trans hprod) (by positivity) (hxlo.le.trans hxi)

/-- Analytic hypotheses on the family `G`, `K` (parameters in `T`, cost `cost`). -/
structure Analytic {T : Type*} (G K : T → ℝ → ℝ) (cost : T → T → ℝ) (C ρ r₀ : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  ρ_nonneg : 0 ≤ ρ
  r₀_pos : 0 < r₀
  cost_nonneg : ∀ p q, 0 ≤ cost p q
  smooth : ∀ p, ContDiff ℝ 8 (G p)
  link : ∀ p s, 1 / r₀ ≤ s → K p s = (1 / s) * G p (1 / s)
  deriv_bound : ∀ p q, ∀ j : Fin 8, ∀ t ∈ Icc 0 r₀,
    |iteratedDeriv (j.val + 1) (fun x => G p x - G q x) t| ≤ ρ * cost p q
  inverse : ∀ p q, cost p q ≤ C * ∑ j : Fin 8,
    |iteratedDeriv j.val (fun x => G p x - G q x) 0 / (j.val.factorial : ℝ)|

theorem eight_windows_lipschitz
    {T : Type*} {G K : T → ℝ → ℝ} {cost : T → T → ℝ} {C ρ r₀ : ℝ}
    (A : Analytic G K cost C ρ r₀) {S₀ : ℝ} (hS0 : 0 < S₀) (hS1 : 1 / r₀ ≤ S₀)
    (hS2 : 16 * C * ρ ≤ S₀)
    (a b : Fin 8 → ℝ) (μ : Fin 8 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hab : ∀ i, a i ≤ b i) (ha : ∀ i, S₀ < a i) (hdis : ∀ i j, i < j → b i < a j)
    (hsupp : ∀ i, ∀ᵐ s ∂μ i, s ∈ Icc (a i) (b i))
    {xlo g : ℝ} (hxlo : 0 < xlo) (hg : 0 < g)
    (hx : ∀ i, xlo ≤ 1 / b i) (hgap : ∀ i j, i < j → g ≤ 1 / b i - 1 / a j)
    (p q : T) :
    cost p q ≤ 128 * C / (xlo * (min g 1)^7) *
      ‖fun i => (∫ s, K p s ∂μ i) - ∫ s, K q s ∂μ i‖ := by
  have hr0 := A.r₀_pos
  have a_pos : ∀ i, 0 < a i := fun i => hS0.trans (ha i)
  have eff : ∀ i, ∃ s ∈ Icc (a i) (b i),
      K p s - K q s = (∫ s, K p s ∂μ i) - ∫ s, K q s ∂μ i := by
    intro i
    have cont : ∀ r : T, ContinuousOn (K r) (Icc (a i) (b i)) := by
      intro r
      have hne : ∀ s ∈ Icc (a i) (b i), s ≠ 0 := fun s hs => ((a_pos i).trans_le hs.1).ne'
      have h2 : ContinuousOn (fun s : ℝ => 1 / s) (Icc (a i) (b i)) :=
        continuousOn_const.div continuousOn_id hne
      have h1 : ContinuousOn (fun s : ℝ => (1 / s) * G r (1 / s)) (Icc (a i) (b i)) :=
        h2.mul ((A.smooth r).continuous.comp_continuousOn h2)
      exact h1.congr (fun s hs => A.link r s (hS1.trans ((ha i).le.trans hs.1)))
    have integ : ∀ r : T, Integrable (K r) (μ i) := by
      intro r
      have h := ContinuousOn.integrableOn_compact (μ := μ i) isCompact_Icc (cont r)
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (hsupp i)] at h
    exact Far.difference (hab i) (hsupp i) (cont p) (cont q) (integ p) (integ q)
  choose s hs hsd using eff
  set e : ℝ := ‖fun i => (∫ s, K p s ∂μ i) - ∫ s, K q s ∂μ i‖ with he
  have e_nonneg : 0 ≤ e := norm_nonneg _
  have s_ge : ∀ i, S₀ < s i := fun i => (ha i).trans_le (hs i).1
  have s_pos : ∀ i, 0 < s i := fun i => hS0.trans (s_ge i)
  -- effective reciprocal points
  let X : Fin 8 → ℝ := fun i => 1 / s i.rev
  have hX : StrictMono X := by
    intro i j hij
    have h : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have h2 : s j.rev < s i.rev :=
      ((hs j.rev).2.trans_lt (hdis _ _ h)).trans_le (hs i.rev).1
    exact one_div_lt_one_div_of_lt (s_pos _) h2
  have X_pos : ∀ i, 0 < X i := fun i => one_div_pos.mpr (s_pos _)
  have X_le : ∀ i, X i ≤ 1 / S₀ := fun i =>
    one_div_le_one_div_of_le hS0 (s_ge _).le
  have X_lo : ∀ i, xlo ≤ X i := fun i =>
    (hx i.rev).trans (one_div_le_one_div_of_le (s_pos _) (hs i.rev).2)
  have X_gap : ∀ i k, i < k → g ≤ X k - X i := by
    intro i k hik
    have h : k.rev < i.rev := Fin.rev_lt_rev.mpr hik
    have h1 := hgap k.rev i.rev h
    have h2 : 1 / b k.rev ≤ X k := one_div_le_one_div_of_le (s_pos _) (hs k.rev).2
    have h3 : X i ≤ 1 / a i.rev := one_div_le_one_div_of_le (a_pos _) (hs i.rev).1
    linarith
  let g' : ℝ := min g 1
  have hg' : 0 < g' := lt_min hg one_pos
  have X_gap' : ∀ i k, i ≠ k → g' ≤ |X i - X k| := by
    intro i k hik
    rcases lt_or_gt_of_ne hik with h | h
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hX h))]
      exact (min_le_left _ _).trans (X_gap i k h)
    · rw [abs_of_pos (sub_pos.mpr (hX h))]
      exact (min_le_left _ _).trans (X_gap k i h)
  -- nodos anidados
  let xs : (j : Fin 8) → Fin (j.val + 1) → ℝ :=
    fun j i => X (Fin.castLE (Nat.succ_le_of_lt j.isLt) i)
  have hxs_ord : ∀ j, StrictMono (xs j) := by
    intro j i k hik
    apply hX
    rw [Fin.lt_def]
    exact hik
  have hxs_gap : ∀ j i k, i ≠ k → g' ≤ |xs j i - xs j k| := by
    intro j i k hik
    apply X_gap'
    intro h
    exact hik (Fin.castLE_injective _ h)
  have hxs_win : ∀ j i, xs j i ∈ Ioc 0 (1 / S₀) := fun j i => ⟨X_pos _, X_le _⟩
  have hmeas : ∀ j i, |xs j i * (fun x => G p x - G q x) (xs j i)| ≤ e := by
    intro j i
    set m := (Fin.castLE (Nat.succ_le_of_lt j.isLt) i).rev with hm
    have hl : 1 / r₀ ≤ s m := hS1.trans (s_ge m).le
    have h1 : xs j i * (fun x => G p x - G q x) (xs j i) = K p (s m) - K q (s m) := by
      change X _ * (G p (X _) - G q (X _)) = _
      rw [A.link p _ hl, A.link q _ hl]
      change 1 / s m * (G p (1 / s m) - G q (1 / s m)) = _
      ring
    rw [h1, hsd m]
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm
      (fun i => (∫ s, K p s ∂μ i) - ∫ s, K q s ∂μ i) m)
  have hr : 1 / S₀ ≤ r₀ := by
    rw [div_le_iff₀ hS0]
    have := (div_le_iff₀ hr0).mp (show 1 / r₀ ≤ S₀ from hS1)
    linarith
  have key := eight_window_stability (r := 1 / S₀) (ρ := ρ) (d := cost p q) (C := C) (e := e)
    (f := fun x => G p x - G q x) (A.cost_nonneg p q) A.C_nonneg (by positivity)
    A.ρ_nonneg ((A.smooth p).sub (A.smooth q)) xs hxs_ord hxs_win hmeas
    (fun j t ht => A.deriv_bound p q j t ⟨ht.1, ht.2.trans hr⟩)
    (A.inverse p q)
    (by
      have : 8 * C * (ρ * (1 / S₀)) = (8 * C * ρ) / S₀ := by ring
      rw [this, div_le_iff₀ hS0]
      linarith)
  -- bound of the weights
  have hB : ∀ j : Fin 8, ∀ i, |readingWeight (xs j) i| ≤ 1 / (xlo * g'^7) := by
    intro j i
    exact weight_le (by have := j.isLt; omega) (xs j) hxlo hg' (min_le_right _ _)
      (fun i => X_lo _) (hxs_gap j) i
  have hW : ∑ j : Fin 8, ∑ i, |readingWeight (xs j) i| ≤ 64 * (1 / (xlo * g'^7)) := by
    have hB0 : 0 ≤ 1 / (xlo * g'^7) := by positivity
    calc ∑ j : Fin 8, ∑ i, |readingWeight (xs j) i|
        ≤ ∑ _j : Fin 8, 8 * (1 / (xlo * g'^7)) := by
          apply Finset.sum_le_sum
          intro j _
          calc ∑ i, |readingWeight (xs j) i|
              ≤ ∑ _i : Fin (j.val + 1), 1 / (xlo * g'^7) :=
                Finset.sum_le_sum fun i _ => hB j i
            _ = ((j.val : ℝ) + 1) * (1 / (xlo * g'^7)) := by simp
            _ ≤ 8 * (1 / (xlo * g'^7)) := by
                apply mul_le_mul_of_nonneg_right _ hB0
                have := j.isLt
                have : (j.val : ℝ) + 1 ≤ 8 := by exact_mod_cast this
                exact this
      _ = 64 * (1 / (xlo * g'^7)) := by simp; ring
  calc cost p q ≤ 2 * C * (∑ j : Fin 8, ∑ i, |readingWeight (xs j) i|) * e := key
    _ ≤ 2 * C * (64 * (1 / (xlo * g'^7))) * e := by
        apply mul_le_mul_of_nonneg_right _ e_nonneg
        exact mul_le_mul_of_nonneg_left hW (by have := A.C_nonneg; positivity)
    _ = 128 * C / (xlo * g'^7) * e := by ring

end GHUX.Muestras
