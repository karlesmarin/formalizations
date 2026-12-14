/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.MuestrasLower
public import Formalizations.Physics.GHUX.MuestrasStatement

/-!
# Assembly of `th:muestras` under the premises of the bridge (GHU X, T12)

`Bridge mmin` groups what the text takes from the previous sections and is not closed here: a
family `G p` (`G(x) = K(1/x)/x`), the analytic bounds of `MuestrasAbstract.Analytic` (inverse
bound for moments = `th:activa`, and a uniform bound of the next derivative on the box) and a pair
of geometries of the subbox with the first seven moments equal (appendix `app:ocho`). With that,
and the non-injectivity with seven readings (clause 2, which requires invariance of domain), the
three clauses of `th:muestras` are proved.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open MeasureTheory Set Asymptotics Filter GHUX.Spectral
open scoped ContDiff

namespace Design

/-- Lowering of `S₀` in a design. -/
def mono {n : ℕ} {S₁ S₀ : ℝ} (h : S₁ ≤ S₀) (D : Design n S₀) : Design n S₁ where
  win := D.win
  above i := lt_of_le_of_lt h (D.above i)
  disjoint := D.disjoint

end Design

/-- Premises of the physical bridge, the inverse bound for moments and the two branches. -/
structure Bridge (mmin : ℝ) where
  G : Parameters → ℝ → ℝ
  C : ℝ
  ρ : ℝ
  r₀ : ℝ
  analytic : Analytic (T := SubBox mmin) (fun p => G p.1) (fun p => response p.1)
    (fun p q => paramDist p.1 q.1) C ρ r₀
  pair : ∃ p q : SubBox mmin, 0 < paramDist p.1 q.1 ∧
    ∀ k < 7, iteratedDeriv k (fun x => G p.1 x - G q.1 x) 0 = 0

theorem lip_mem {mmin : ℝ} (B : Bridge mmin) {S₀ : ℝ} (hS0 : 0 < S₀) (hS1 : 1 / B.r₀ ≤ S₀)
    (hS2 : 16 * B.C * B.ρ ≤ S₀) (W : Fin 8 → Window) (ha : ∀ i, S₀ < (W i).lo)
    (hdis : ∀ i j, i < j → (W i).hi < (W j).lo) {xlo g : ℝ} (hxlo : 0 < xlo) (hg : 0 < g)
    (hx : ∀ i, xlo ≤ 1 / (W i).hi) (hgap : ∀ i j, i < j → g ≤ 1 / (W i).hi - 1 / (W j).lo) :
    128 * B.C / (xlo * (min g 1) ^ 7) ∈ LipSet mmin W := by
  refine ⟨?_, ?_⟩
  · have := B.analytic.C_nonneg
    have : 0 < min g 1 := lt_min hg one_pos
    positivity
  · intro p hp q hq
    exact eight_windows_lipschitz B.analytic hS0 hS1 hS2 (fun i => (W i).lo)
      (fun i => (W i).hi) (fun i => (W i).μ) (fun i => (W i).le) ha hdis
      (fun i => (W i).supp) hxlo hg hx hgap ⟨p, hp⟩ ⟨q, hq⟩

theorem lip_lower {mmin : ℝ} (B : Bridge mmin) {amin : ℝ} (hamin : 0 < amin)
    (hS1 : 1 / B.r₀ ≤ amin) (W : Fin 8 → Window) (ha : ∀ i, amin ≤ (W i).lo)
    {Λ : ℝ} (hΛ : Λ ∈ LipSet mmin W) : amin ^ 8 ≤ Λ * B.ρ := by
  obtain ⟨p, q, hd, hz⟩ := B.pair
  exact lower_of_seven_equal B.analytic hamin hS1 (fun i => (W i).lo) (fun i => (W i).hi)
    (fun i => (W i).μ) (fun i => (W i).le) ha (fun i => (W i).supp) hd hz
    (hΛ.2 p.1 p.2 q.1 q.2)

theorem lipCost_nonneg (mmin : ℝ) {n : ℕ} (W : Fin n → Window) : 0 ≤ lipCost mmin W :=
  Real.sInf_nonneg fun _ h => h.1

theorem lipSet_mono {mmin : ℝ} {n : ℕ} {W : Fin n → Window} {a b : ℝ} (h : a ∈ LipSet mmin W)
    (hab : a ≤ b) : b ∈ LipSet mmin W :=
  ⟨h.1.trans hab, fun p hp q hq =>
    (h.2 p hp q hq).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩

theorem muestras_of_bridge {mmin : ℝ} (B : Bridge mmin)
    (seven : ∃ S₁ : ℝ, ∀ D : Design 7 S₁, ¬ Set.InjOn (readingsW D.win) (SubBox mmin)) :
    ThMuestras mmin := by
  obtain ⟨S₁, hseven⟩ := seven
  have hC := B.analytic.C_nonneg
  have hρ0 := B.analytic.ρ_nonneg
  have hr0 := B.analytic.r₀_pos
  set S₀ : ℝ := max (max (1 / B.r₀) (16 * B.C * B.ρ)) S₁ + 1 with hS₀
  have hS1 : 1 / B.r₀ < S₀ := by
    have := le_max_left (1 / B.r₀) (16 * B.C * B.ρ)
    have := le_max_left (max (1 / B.r₀) (16 * B.C * B.ρ)) S₁
    linarith
  have hS2 : 16 * B.C * B.ρ < S₀ := by
    have := le_max_right (1 / B.r₀) (16 * B.C * B.ρ)
    have := le_max_left (max (1 / B.r₀) (16 * B.C * B.ρ)) S₁
    linarith
  have hS3 : S₁ < S₀ := by
    have := le_max_right (max (1 / B.r₀) (16 * B.C * B.ρ)) S₁
    linarith
  have hS0 : 0 < S₀ := lt_of_le_of_lt (by positivity) hS1
  refine ⟨S₀, hS0, ?_, ?_, ?_⟩
  · intro D
    obtain ⟨xlo, g, hx, hg, hxl, hgl⟩ := design_constants hS0 D
    exact ⟨_, lip_mem B hS0 hS1.le hS2.le D.win D.above D.disjoint hx hg hxl hgl⟩
  · intro D
    exact hseven (D.mono hS3.le)
  · intro D
    obtain ⟨xlo, g, hx, hg, hxl, hgl⟩ := design_constants hS0 D
    have apos : ∀ i, 0 < (D.win i).lo := fun i => hS0.trans (D.above i)
    obtain ⟨amin, hamin, hal⟩ := exists_pos_lower (fun i => (D.win i).lo) apos
    set m : ℝ := min g 1 with hm
    have hm0 : 0 < m := lt_min hg one_pos
    have hm1 : m ≤ 1 := min_le_right _ _
    set c₁ : ℝ := 128 * B.C / (xlo * m ^ 7) with hc₁
    set L₀ : ℝ := max 1 (1 / (B.r₀ * amin)) with hL₀
    have hL₀1 : 1 ≤ L₀ := le_max_left _ _
    have hL0pos : 0 < L₀ := lt_of_lt_of_le one_pos hL₀1
    -- data of the dilated window
    have dil_lo : ∀ L : ℝ, 0 < L → ∀ i, ((D.win i).dilate' L).lo = L * (D.win i).lo := by
      intro L hL i
      simp [Window.dilate', hL, Window.dilate]
    have dil_hi : ∀ L : ℝ, 0 < L → ∀ i, ((D.win i).dilate' L).hi = L * (D.win i).hi := by
      intro L hL i
      simp [Window.dilate', hL, Window.dilate]
    -- upper bound: the constant belongs to the set
    have upper : ∀ L : ℝ, 1 ≤ L → c₁ * L ^ 8 ∈ LipSet mmin (dilateW L D.win) := by
      intro L hL
      have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
      have hSL : S₀ ≤ L * S₀ := le_mul_of_one_le_left hS0.le hL
      have key := lip_mem B (S₀ := L * S₀) (by positivity)
        (hS1.le.trans hSL) (hS2.le.trans hSL) (dilateW L D.win)
        (by
          intro i
          change L * S₀ < ((D.win i).dilate' L).lo
          rw [dil_lo L hLpos i]
          exact mul_lt_mul_of_pos_left (D.above i) hLpos)
        (by
          intro i j hij
          change ((D.win i).dilate' L).hi < ((D.win j).dilate' L).lo
          rw [dil_hi L hLpos i, dil_lo L hLpos j]
          exact mul_lt_mul_of_pos_left (D.disjoint i j hij) hLpos)
        (xlo := xlo / L) (g := g / L) (div_pos hx hLpos) (div_pos hg hLpos)
        (by
          intro i
          change xlo / L ≤ 1 / ((D.win i).dilate' L).hi
          rw [dil_hi L hLpos i]
          have e : 1 / (L * (D.win i).hi) = (1 / (D.win i).hi) / L := by field_simp
          rw [e]
          exact div_le_div_of_nonneg_right (hxl i) hLpos.le)
        (by
          intro i j hij
          change g / L ≤ 1 / ((D.win i).dilate' L).hi - 1 / ((D.win j).dilate' L).lo
          rw [dil_hi L hLpos i, dil_lo L hLpos j]
          have e : 1 / (L * (D.win i).hi) - 1 / (L * (D.win j).lo) =
              (1 / (D.win i).hi - 1 / (D.win j).lo) / L := by field_simp
          rw [e]
          exact div_le_div_of_nonneg_right (hgl i j hij) hLpos.le)
      refine lipSet_mono key ?_
      have h1 : m / L ≤ min (g / L) 1 := by
        refine le_min ?_ ?_
        · exact div_le_div_of_nonneg_right (min_le_left _ _) hLpos.le
        · rw [div_le_one hLpos]; exact hm1.trans hL
      have h2 : (m / L) ^ 7 ≤ (min (g / L) 1) ^ 7 :=
        pow_le_pow_left₀ (div_pos hm0 hLpos).le h1 7
      have h3 : xlo * m ^ 7 / L ^ 8 ≤ xlo / L * (min (g / L) 1) ^ 7 := by
        have : xlo * m ^ 7 / L ^ 8 = xlo / L * (m / L) ^ 7 := by field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left h2 (div_pos hx hLpos).le
      have h4 : 128 * B.C / (xlo / L * (min (g / L) 1) ^ 7) ≤ 128 * B.C / (xlo * m ^ 7 / L ^ 8) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h3
      have e : 128 * B.C / (xlo * m ^ 7 / L ^ 8) = c₁ * L ^ 8 := by
        rw [hc₁]; field_simp
      exact h4.trans e.le
    -- cota inferior
    have lower : ∀ L : ℝ, L₀ ≤ L → ∀ Λ ∈ LipSet mmin (dilateW L D.win),
        (L * amin) ^ 8 ≤ Λ * B.ρ := by
      intro L hL Λ hΛ
      have hLpos : 0 < L := lt_of_lt_of_le hL0pos hL
      have hLamin : 1 / B.r₀ ≤ L * amin := by
        have h1 : 1 / (B.r₀ * amin) ≤ L := (le_max_right _ _).trans hL
        have h2 : 1 / (B.r₀ * amin) * amin ≤ L * amin :=
          mul_le_mul_of_nonneg_right h1 hamin.le
        have e : 1 / (B.r₀ * amin) * amin = 1 / B.r₀ := by field_simp
        linarith
      exact lip_lower B (by positivity) hLamin (dilateW L D.win)
        (by
          intro i
          change L * amin ≤ ((D.win i).dilate' L).lo
          rw [dil_lo L hLpos i]
          exact mul_le_mul_of_nonneg_left (hal i) hLpos.le) hΛ
    have hρ : 0 < B.ρ := by
      have h := lower L₀ le_rfl _ (upper L₀ hL₀1)
      by_contra hneg
      have hneg' : B.ρ ≤ 0 := not_lt.mp hneg
      have h0 : 0 ≤ c₁ * L₀ ^ 8 := by positivity
      have := mul_nonpos_of_nonneg_of_nonpos h0 hneg'
      have hp : 0 < (L₀ * amin) ^ 8 := by positivity
      linarith
    have nonempty : ∀ L : ℝ, 1 ≤ L → (LipSet mmin (dilateW L D.win)).Nonempty :=
      fun L hL => ⟨_, upper L hL⟩
    have bdd : ∀ L : ℝ, BddBelow (LipSet mmin (dilateW L D.win)) :=
      fun L => ⟨0, fun x hx => hx.1⟩
    constructor
    · refine IsBigO.of_bound c₁ ?_
      filter_upwards [eventually_ge_atTop L₀] with L hL
      have hLpos : 0 < L := lt_of_lt_of_le hL0pos hL
      have h1 : lipCost mmin (dilateW L D.win) ≤ c₁ * L ^ 8 :=
        csInf_le (bdd L) (upper L (hL₀1.trans hL))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (lipCost_nonneg _ _),
        abs_of_pos (by positivity)]
      exact h1
    · refine IsBigO.of_bound (B.ρ / amin ^ 8) ?_
      filter_upwards [eventually_ge_atTop L₀] with L hL
      have hLpos : 0 < L := lt_of_lt_of_le hL0pos hL
      have h1 : (L * amin) ^ 8 / B.ρ ≤ lipCost mmin (dilateW L D.win) :=
        le_csInf (nonempty L (hL₀1.trans hL)) (fun Λ hΛ => by
          rw [div_le_iff₀ hρ]; exact lower L hL Λ hΛ)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
        abs_of_nonneg (lipCost_nonneg _ _)]
      have hA : 0 < amin ^ 8 := by positivity
      have e : (L * amin) ^ 8 / B.ρ = amin ^ 8 / B.ρ * L ^ 8 := by ring
      rw [e] at h1
      have h2 : L ^ 8 ≤ B.ρ / amin ^ 8 * lipCost mmin (dilateW L D.win) := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ B.ρ / amin ^ 8 by positivity)
        have e2 : B.ρ / amin ^ 8 * (amin ^ 8 / B.ρ * L ^ 8) = L ^ 8 := by field_simp
        linarith
      exact h2

/-- Complete statement `th:muestras` (every `m_min` in `(0, 1/25)`) under the premises per `m_min`. -/
theorem th_muestras_of_premises
    (B : ∀ mmin : ℝ, 0 < mmin → mmin < 1 / 25 → Bridge mmin)
    (seven : ∀ mmin : ℝ, 0 < mmin → mmin < 1 / 25 →
      ∃ S₁ : ℝ, ∀ D : Design 7 S₁, ¬ Set.InjOn (readingsW D.win) (SubBox mmin)) :
    ThMuestrasStatement :=
  fun mmin h0 h1 => muestras_of_bridge (B mmin h0 h1) (seven mmin h0 h1)

end GHUX.Muestras
