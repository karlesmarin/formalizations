/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.MuestrasEven
public import Formalizations.Physics.GHUX.MuestrasStatement

/-!
# H2 of T12 (reduction): an observable even in `h = (α,β)` is Lipschitz in `(γ, hh^T)`

`lipschitz_of_even`: if `Φ : Parameters → ℝ` is even in `h` (`Φ(γ,-h) = Φ(γ,h)`), `Lγ`-Lipschitz
in `γ` at fixed `h`, and for each fixed `γ` its gradient in `h` satisfies
`‖f'(z) - f'(0)‖ ≤ Lg ‖z‖` on the quadrant, then `|Φ p - Φ q| ≤ (Lγ + √2 Lg) · paramDist p q` on
the quadrant `α, β ≥ 0`. This reduces the premise `DerivBound` (H2) to bounds of first and second
derivatives of `∂ₓ^j G` in `γ` and `h` (joint smoothness + compactness, not done here).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open GHUX.Spectral

noncomputable section

/-- Passage from the sup norm of `ℝ × ℝ` to the Euclidean/Frobenius one. -/
theorem sup_le_euc {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    max ‖((a, b) : ℝ × ℝ)‖ ‖((a', b') : ℝ × ℝ)‖ * ‖((a, b) : ℝ × ℝ) - (a', b')‖ ≤
      Real.sqrt 2 * Real.sqrt ((a ^ 2 - a' ^ 2) ^ 2 + 2 * (a * b - a' * b') ^ 2 +
        (b ^ 2 - b' ^ 2) ^ 2) := by
  have hn : ∀ x y : ℝ, ‖((x, y) : ℝ × ℝ)‖ ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
    intro x y
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact Real.abs_le_sqrt (by nlinarith [sq_nonneg y])
    · exact Real.abs_le_sqrt (by nlinarith [sq_nonneg x])
  have h1 : ‖((a, b) : ℝ × ℝ)‖ ≤ Real.sqrt (max (a ^ 2 + b ^ 2) (a' ^ 2 + b' ^ 2)) :=
    (hn a b).trans (Real.sqrt_le_sqrt (le_max_left _ _))
  have h2 : ‖((a', b') : ℝ × ℝ)‖ ≤ Real.sqrt (max (a ^ 2 + b ^ 2) (a' ^ 2 + b' ^ 2)) :=
    (hn a' b').trans (Real.sqrt_le_sqrt (le_max_right _ _))
  have h3 : ‖((a, b) : ℝ × ℝ) - (a', b')‖ ≤ Real.sqrt ((a - a') ^ 2 + (b - b') ^ 2) := by
    have := hn (a - a') (b - b')
    simpa using this
  calc max ‖((a, b) : ℝ × ℝ)‖ ‖((a', b') : ℝ × ℝ)‖ * ‖((a, b) : ℝ × ℝ) - (a', b')‖
      ≤ Real.sqrt (max (a ^ 2 + b ^ 2) (a' ^ 2 + b' ^ 2)) *
          Real.sqrt ((a - a') ^ 2 + (b - b') ^ 2) :=
        mul_le_mul (max_le h1 h2) h3 (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (max (a ^ 2 + b ^ 2) (a' ^ 2 + b' ^ 2) * ((a - a') ^ 2 + (b - b') ^ 2)) :=
        (Real.sqrt_mul (le_max_of_le_left (by positivity)) _).symm
    _ ≤ Real.sqrt (2 * ((a ^ 2 - a' ^ 2) ^ 2 + 2 * (a * b - a' * b') ^ 2 +
        (b ^ 2 - b' ^ 2) ^ 2)) := Real.sqrt_le_sqrt (geom ha hb ha' hb')
    _ = _ := Real.sqrt_mul (by norm_num) _

theorem lipschitz_of_even {Φ : Parameters → ℝ} {Lγ Lg : ℝ} (hLγ : 0 ≤ Lγ) (hLg : 0 ≤ Lg)
    (hev : ∀ p : Parameters, Φ { p with a := -p.a, b := -p.b } = Φ p)
    (hγ : ∀ p q : Parameters, p.a = q.a → p.b = q.b →
      |Φ p - Φ q| ≤ Lγ * Real.sqrt (∑ i, (gammaVec p i - gammaVec q i) ^ 2))
    (hd : ∀ q : Parameters, ∀ z : ℝ × ℝ, 0 ≤ z.1 → 0 ≤ z.2 →
      DifferentiableAt ℝ (fun w : ℝ × ℝ => Φ { q with a := w.1, b := w.2 }) z)
    (hL : ∀ q : Parameters, ∀ z : ℝ × ℝ, 0 ≤ z.1 → 0 ≤ z.2 →
      ‖fderiv ℝ (fun w : ℝ × ℝ => Φ { q with a := w.1, b := w.2 }) z -
        fderiv ℝ (fun w : ℝ × ℝ => Φ { q with a := w.1, b := w.2 }) 0‖ ≤ Lg * ‖z‖)
    {p q : Parameters} (hpa : 0 ≤ p.a) (hpb : 0 ≤ p.b) (hqa : 0 ≤ q.a) (hqb : 0 ≤ q.b) :
    |Φ p - Φ q| ≤ (Lγ + Real.sqrt 2 * Lg) * paramDist p q := by
  let p' : Parameters := { q with a := p.a, b := p.b }
  have h1 : |Φ p - Φ p'| ≤ Lγ * Real.sqrt (∑ i, (gammaVec p i - gammaVec q i) ^ 2) := by
    have := hγ p p' rfl rfl
    have e : ∀ i, gammaVec p' i = gammaVec q i := by
      intro i; fin_cases i <;> rfl
    simpa [e] using this
  have hev' : ∀ z : ℝ × ℝ, (fun w : ℝ × ℝ => Φ { q with a := w.1, b := w.2 }) (-z) =
      (fun w : ℝ × ℝ => Φ { q with a := w.1, b := w.2 }) z := by
    intro z
    exact hev { q with a := z.1, b := z.2 }
  have h2' := even_lipschitz hLg hev' (hd q) (hL q) (h := (p.a, p.b)) (h' := (q.a, q.b))
    hpa hpb hqa hqb
  have h2 : |Φ p' - Φ q| ≤ Real.sqrt 2 * Lg * Real.sqrt (∑ i, ∑ j, (hhMat p i j - hhMat q i j) ^ 2) := by
    have hS : ∑ i, ∑ j, (hhMat p i j - hhMat q i j) ^ 2 =
        (p.a ^ 2 - q.a ^ 2) ^ 2 + 2 * (p.a * p.b - q.a * q.b) ^ 2 + (p.b ^ 2 - q.b ^ 2) ^ 2 := by
      simp [hhMat, Fin.sum_univ_two]; ring
    rw [hS]
    have := sup_le_euc hpa hpb hqa hqb
    calc |Φ p' - Φ q| ≤ Lg * max ‖((p.a, p.b) : ℝ × ℝ)‖ ‖((q.a, q.b) : ℝ × ℝ)‖ *
          ‖((p.a, p.b) : ℝ × ℝ) - (q.a, q.b)‖ := h2'
      _ = Lg * (max ‖((p.a, p.b) : ℝ × ℝ)‖ ‖((q.a, q.b) : ℝ × ℝ)‖ *
          ‖((p.a, p.b) : ℝ × ℝ) - (q.a, q.b)‖) := by ring
      _ ≤ Lg * (Real.sqrt 2 * Real.sqrt ((p.a ^ 2 - q.a ^ 2) ^ 2 + 2 * (p.a * p.b - q.a * q.b) ^ 2 +
          (p.b ^ 2 - q.b ^ 2) ^ 2)) := mul_le_mul_of_nonneg_left this hLg
      _ = _ := by ring
  have hsum := (abs_sub_le (Φ p) (Φ p') (Φ q))
  unfold paramDist
  have hs1 := Real.sqrt_nonneg (∑ i, (gammaVec p i - gammaVec q i) ^ 2)
  have hs2 := Real.sqrt_nonneg (∑ i, ∑ j, (hhMat p i j - hhMat q i j) ^ 2)
  have hr2 : 0 ≤ Real.sqrt 2 * Lg := mul_nonneg (Real.sqrt_nonneg _) hLg
  nlinarith [mul_nonneg hLγ hs2, mul_nonneg hr2 hs1]

/-- Version with a set `S` of parameters and a convex set `Z` of `h`: all the analytic hypotheses
are required only on `S` / `Z`. -/
theorem lipschitz_of_even_conv {Φ : Parameters → ℝ} {Lγ Lg : ℝ} {S : Set Parameters}
    {Z : Set (ℝ × ℝ)} (hZc : Convex ℝ Z) (hZ0 : (0 : ℝ × ℝ) ∈ Z)
    (hLγ : 0 ≤ Lγ) (hLg : 0 ≤ Lg)
    (hS : ∀ p ∈ S, ∀ q ∈ S, ({ q with a := p.a, b := p.b } : Parameters) ∈ S)
    (hSZ : ∀ p ∈ S, ((p.a, p.b) : ℝ × ℝ) ∈ Z) (hSnn : ∀ p ∈ S, 0 ≤ p.a ∧ 0 ≤ p.b)
    (hev : ∀ p : Parameters, Φ { p with a := -p.a, b := -p.b } = Φ p)
    (hγ : ∀ p ∈ S, ∀ q ∈ S, p.a = q.a → p.b = q.b →
      |Φ p - Φ q| ≤ Lγ * Real.sqrt (∑ i, (gammaVec p i - gammaVec q i) ^ 2))
    (hd : ∀ q ∈ S, ∀ z ∈ Z,
      DifferentiableAt ℝ (fun w : ℝ × ℝ => Φ { q with a := w.1, b := w.2 }) z)
    (hL : ∀ q ∈ S, ∀ z ∈ Z,
      ‖fderiv ℝ (fun w : ℝ × ℝ => Φ { q with a := w.1, b := w.2 }) z -
        fderiv ℝ (fun w : ℝ × ℝ => Φ { q with a := w.1, b := w.2 }) 0‖ ≤ Lg * ‖z‖)
    {p q : Parameters} (hp : p ∈ S) (hq : q ∈ S) :
    |Φ p - Φ q| ≤ (Lγ + Real.sqrt 2 * Lg) * paramDist p q := by
  obtain ⟨hpa, hpb⟩ := hSnn p hp
  obtain ⟨hqa, hqb⟩ := hSnn q hq
  have hp' : ({ q with a := p.a, b := p.b } : Parameters) ∈ S := hS p hp q hq
  have h1 : |Φ p - Φ { q with a := p.a, b := p.b }| ≤
      Lγ * Real.sqrt (∑ i, (gammaVec p i - gammaVec q i) ^ 2) := by
    have := hγ p hp _ hp' rfl rfl
    have e : ∀ i, gammaVec { q with a := p.a, b := p.b } i = gammaVec q i := by
      intro i; fin_cases i <;> rfl
    simpa [e] using this
  have hev' : ∀ z : ℝ × ℝ, (fun w : ℝ × ℝ => Φ { q with a := w.1, b := w.2 }) (-z) =
      (fun w : ℝ × ℝ => Φ { q with a := w.1, b := w.2 }) z := by
    intro z
    exact hev { q with a := z.1, b := z.2 }
  have h2' := even_lipschitz_conv hZc hZ0 hLg hev' (hd q hq) (hL q hq) (hSZ p hp) (hSZ q hq)
  have h2 : |Φ { q with a := p.a, b := p.b } - Φ q| ≤
      Real.sqrt 2 * Lg * Real.sqrt (∑ i, ∑ j, (hhMat p i j - hhMat q i j) ^ 2) := by
    have hS' : ∑ i, ∑ j, (hhMat p i j - hhMat q i j) ^ 2 =
        (p.a ^ 2 - q.a ^ 2) ^ 2 + 2 * (p.a * p.b - q.a * q.b) ^ 2 + (p.b ^ 2 - q.b ^ 2) ^ 2 := by
      simp [hhMat, Fin.sum_univ_two]; ring
    rw [hS']
    have := sup_le_euc hpa hpb hqa hqb
    calc |Φ { q with a := p.a, b := p.b } - Φ q| ≤
          Lg * max ‖((p.a, p.b) : ℝ × ℝ)‖ ‖((q.a, q.b) : ℝ × ℝ)‖ *
            ‖((p.a, p.b) : ℝ × ℝ) - (q.a, q.b)‖ := h2'
      _ = Lg * (max ‖((p.a, p.b) : ℝ × ℝ)‖ ‖((q.a, q.b) : ℝ × ℝ)‖ *
          ‖((p.a, p.b) : ℝ × ℝ) - (q.a, q.b)‖) := by ring
      _ ≤ Lg * (Real.sqrt 2 * Real.sqrt ((p.a ^ 2 - q.a ^ 2) ^ 2 +
          2 * (p.a * p.b - q.a * q.b) ^ 2 + (p.b ^ 2 - q.b ^ 2) ^ 2)) :=
            mul_le_mul_of_nonneg_left this hLg
      _ = _ := by ring
  have hsum := (abs_sub_le (Φ p) (Φ { q with a := p.a, b := p.b }) (Φ q))
  unfold paramDist
  have hs1 := Real.sqrt_nonneg (∑ i, (gammaVec p i - gammaVec q i) ^ 2)
  have hs2 := Real.sqrt_nonneg (∑ i, ∑ j, (hhMat p i j - hhMat q i j) ^ 2)
  have hr2 : 0 ≤ Real.sqrt 2 * Lg := mul_nonneg (Real.sqrt_nonneg _) hLg
  nlinarith [mul_nonneg hLγ hs2, mul_nonneg hr2 hs1]

end

end GHUX.Muestras
