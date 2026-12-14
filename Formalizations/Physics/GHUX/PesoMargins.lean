/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Margins of the appendix of `lem:peso` (GHU X, T8)

Each margin inequality of `paper/cotasactivas.tex`, lines 86-135, as a lemma of its own over
real variables with the hypotheses of the box already extracted (`4.16 ≤ u ≤ 5.44`, `P ≤ 0.41`,
`N ≤ 0.0016`, `0.04 ≤ r² ≤ 0.25`, …). The numbers are those of `verificacion/peso.py`
(function `margins`); each lemma indicates the check of `peso.py` that it reproduces.
All margins close with `nlinarith`; none is left open.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

/-! ### Relative scale and trace (`peso.py`: "relative scale", "trace") -/

/-- Each `H_i` is in `(0.84, 1.16)`: `H₁c₁ = H₂c₂` (same trace `5u+R+N`), `H₁+H₂ = 2`,
`c_i = 5A_i + r_i² + m_i² ∈ [20.84, 27.4516]` (cotasactivas.tex, lines 87-88). -/
theorem m_H (H1 H2 c1 c2 : ℝ) (hs : H1 + H2 = 2) (h : H1 * c1 = H2 * c2)
    (hc1 : (20.84:ℝ) ≤ c1) (hc1' : c1 ≤ 27.4516) (hc2 : (20.84:ℝ) ≤ c2) (hc2' : c2 ≤ 27.4516) :
    (0.84:ℝ) < H1 ∧ H1 < 1.16 := by
  have e : H2 = 2 - H1 := by linarith
  subst e
  constructor
  · by_contra hh
    rw [not_lt] at hh
    nlinarith [mul_nonneg (sub_nonneg.2 hh) (show (0:ℝ) ≤ c1 + c2 by linarith)]
  · by_contra hh
    rw [not_lt] at hh
    nlinarith [mul_nonneg (sub_nonneg.2 hh) (show (0:ℝ) ≤ c1 + c2 by linarith)]

/-- `|δ| < 0.053`: `5δ = -(ΔR + ΔN)` with `H_i ∈ [0.84, 1.16]` and `s_i = r_i² + m_i² ∈ [0.04, 0.2516]`. -/
theorem m_delta (H1 H2 s1 s2 δ : ℝ) (h1 : (0.84:ℝ) ≤ H1) (h1' : H1 ≤ 1.16)
    (h2 : (0.84:ℝ) ≤ H2) (h2' : H2 ≤ 1.16) (hs1 : (0.04:ℝ) ≤ s1) (hs1' : s1 ≤ 0.2516)
    (hs2 : (0.04:ℝ) ≤ s2) (hs2' : s2 ≤ 0.2516) (hδ : 5 * δ = -(H2 * s2 - H1 * s1)) :
    |δ| < 0.053 := by
  rw [abs_lt]
  constructor <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hs2),
      mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 hs1'), mul_nonneg (sub_nonneg.2 h2') (sub_nonneg.2 hs2'),
      mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 h2') (sub_nonneg.2 hs2),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hs1'), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hs2')]

/-- `|ΔN| < 0.002`: `N_i = H_i m_i²`, `m_i² ∈ [0, 0.0016]`. -/
theorem m_dN (H1 H2 n1 n2 : ℝ) (h1' : H1 ≤ 1.16) (h2' : H2 ≤ 1.16) (h1 : 0 ≤ H1) (h2 : 0 ≤ H2)
    (hn1 : 0 ≤ n1) (hn1' : n1 ≤ 0.0016) (hn2 : 0 ≤ n2) (hn2' : n2 ≤ 0.0016) :
    |H2 * n2 - H1 * n1| < 0.002 := by
  rw [abs_lt]
  constructor <;>
    nlinarith [mul_nonneg h1 hn1, mul_nonneg h2 hn2,
      mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 hn1'), mul_nonneg (sub_nonneg.2 h2') (sub_nonneg.2 hn2'),
      mul_nonneg (sub_nonneg.2 h1') hn1, mul_nonneg (sub_nonneg.2 h2') hn2,
      mul_nonneg h1 (sub_nonneg.2 hn1'), mul_nonneg h2 (sub_nonneg.2 hn2')]

/-! ### `0 < K ≤ 1`, `0 < T ≤ 5/2` -/

/-- With means `Q̄, R̄, l̄` and `Q ≤ 2l`, `R ≤ 5l` (from `q/r ≤ 2`, `r/q ≤ 5`), `0 < l̄ < 1/2`,
`K = (1/(2l̄) - 1) Q̄ ∈ (0, 1]` and `T = (1/(2l̄) - 1) R̄ ∈ (0, 5/2]`
(cotasactivas.tex, line 90). -/
theorem m_KT (Q R l : ℝ) (hQ : 0 < Q) (hR : 0 < R) (hl : 0 < l) (hl' : l < 1/2)
    (hQl : Q ≤ 2 * l) (hRl : R ≤ 5 * l) :
    (0 < (1 / (2 * l) - 1) * Q ∧ (1 / (2 * l) - 1) * Q ≤ 1) ∧
    (0 < (1 / (2 * l) - 1) * R ∧ (1 / (2 * l) - 1) * R ≤ 5 / 2) := by
  have h1 : 0 < 1 / (2 * l) - 1 := by
    rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
  have e : (1 / (2 * l) - 1) = (1 - 2 * l) / (2 * l) := by field_simp
  refine ⟨⟨by positivity, ?_⟩, by positivity, ?_⟩
  · rw [e, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  · rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-! ### Bound on `ω` and consequences -/

/-- `|ω| < 0.16` (peso.py: "omega"): `5ω/2 = c₁δ + c₂ΔN + c₃ΔH` with `0 ≤ c₁ ≤ 6.953`,
`0 ≤ c₂ ≤ 6.69`, `|c₃| ≤ 1/2` and `2.56|ΔH| ≤ |δ| + |ω|/8`
(`D = 8 - u ≥ 2.56`; cotasactivas.tex, lines 93-101). -/
theorem m_omega (ω δ dN dH c1 c2 c3 : ℝ) (hc1 : 0 ≤ c1) (hc1' : c1 ≤ 6.953)
    (hc2 : 0 ≤ c2) (hc2' : c2 ≤ 6.69) (hc3 : |c3| ≤ 1/2) (hδ : |δ| < 0.053)
    (hN : |dN| < 0.002) (hH : 2.56 * |dH| ≤ |δ| + |ω| / 8)
    (hω : 5 / 2 * ω = c1 * δ + c2 * dN + c3 * dH) : |ω| < 0.16 := by
  have a1 : |c1 * δ| ≤ 6.953 * 0.053 := by
    rw [abs_mul, abs_of_nonneg hc1]
    exact mul_le_mul hc1' hδ.le (abs_nonneg _) (by norm_num)
  have a2 : |c2 * dN| ≤ 6.69 * 0.002 := by
    rw [abs_mul, abs_of_nonneg hc2]
    exact mul_le_mul hc2' hN.le (abs_nonneg _) (by norm_num)
  have a3 : |c3 * dH| ≤ 1/2 * |dH| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc3 (abs_nonneg _)
  have a4 : |5 / 2 * ω| ≤ |c1 * δ| + |c2 * dN| + |c3 * dH| := by
    rw [hω]
    calc |c1 * δ + c2 * dN + c3 * dH| ≤ |c1 * δ + c2 * dN| + |c3 * dH| := abs_add_le _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  have a5 : |(5:ℝ) / 2 * ω| = 5 / 2 * |ω| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5 / 2)]
  nlinarith [abs_nonneg ω, abs_nonneg dH]

/-- `|ΔH| < 0.03` (cotasactivas.tex, line 101). -/
theorem m_dH (δ ω dH : ℝ) (hδ : |δ| < 0.053) (hω : |ω| < 0.16)
    (hH : 2.56 * |dH| ≤ |δ| + |ω| / 8) : |dH| < 0.03 := by
  nlinarith [abs_nonneg dH]

/-- `v ≥ 1.28` since `v_i = 8H_i²t_i² ≥ 1.28H_i²` and `⟨H²⟩ ≥ 1`
(cotasactivas.tex, line 106). -/
theorem m_vlow (H1 H2 h1 h2 : ℝ) (hs : H1 + H2 = 2) (hh1 : (0.16:ℝ) ≤ h1) (hh2 : (0.16:ℝ) ≤ h2) :
    (1.28:ℝ) ≤ (8 * H1 ^ 2 * h1 + 8 * H2 ^ 2 * h2) / 2 := by
  have e : H2 = 2 - H1 := by linarith
  subst e
  nlinarith [sq_nonneg (H1 - 1), sq_nonneg H1, sq_nonneg (2 - H1)]

/-- Upper bound of the mean of `v`: `v̄ = 8(ū-4) + 2δΔH - 8(ΔH)²` (identity) and
`2δΔH - 8ΔH² ≤ δ²/8 < 0.001` (cotasactivas.tex, line 103; peso.py "H,V"). -/
theorem m_vupp (δ dH : ℝ) (hδ : |δ| < 0.053) : 2 * δ * dH - 8 * dH ^ 2 < 0.001 := by
  have : δ ^ 2 < 0.053 ^ 2 := by
    have := abs_lt.mp hδ
    nlinarith
  nlinarith [sq_nonneg (dH - δ / 8)]

/-- Identity for the mean of `v` with `H̄ = 1`: `⟨8H(u-4H)⟩ = 8(ū-4) + 2δΔH - 8ΔH²`. -/
theorem v_mean (H1 H2 u1 u2 : ℝ) (hs : H1 + H2 = 2) :
    (8 * H1 * (u1 - 4 * H1) + 8 * H2 * (u2 - 4 * H2)) / 2
      = 8 * ((u1 + u2) / 2 - 4) + 2 * (u2 - u1) * (H2 - H1) - 8 * (H2 - H1) ^ 2 := by
  have e : H2 = 2 - H1 := by linarith
  subst e
  ring

/-- `e = δ²/v < 0.0022`. -/
theorem m_e (δ v : ℝ) (hδ : |δ| < 0.053) (hv : (1.28:ℝ) ≤ v) : δ ^ 2 / v < 0.0022 := by
  have : δ ^ 2 < 0.053 ^ 2 := by
    have := abs_lt.mp hδ
    nlinarith
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-! ### Sign of the determinant: `λ, μ, A, Y, W` -/

/-- `0.52 ≤ λ < 0.744` (peso.py: "lambda"), `λ = (u+K+R-N)/(8+K)`. -/
theorem m_lambda (u K R N : ℝ) (hu : (4.16:ℝ) ≤ u) (hu' : u ≤ 5.44) (hK : 0 < K) (hK' : K ≤ 1)
    (hN : 0 ≤ N) (hNR : N ≤ R) (hR : R ≤ 0.25) :
    (0.52:ℝ) ≤ (u + K + R - N) / (8 + K) ∧ (u + K + R - N) / (8 + K) < 0.744 := by
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- `-0.076 < μ < 0.26` (peso.py: "mu"), with `0 ≤ J ≤ l ≤ P/2`, `P ≤ 0.41`. -/
theorem m_mu (l J lm K T R N P : ℝ) (hJ : 0 ≤ J) (hJl : J ≤ l) (hl : l ≤ P / 2) (hP : P ≤ 0.41)
    (hlm : (0.52:ℝ) ≤ lm) (hlm' : lm < 0.744) (hK : 0 < K) (hK' : K ≤ 1) (hT : 0 < T)
    (hT' : T ≤ 5 / 2) (hN : 0 ≤ N) (_hN' : N ≤ 0.0016) (hNR : N ≤ R) (hR : R ≤ 0.25) :
    -0.076 < l - lm * J + ((1 - lm) * (K - T) + R - N) / 16 ∧
      l - lm * J + ((1 - lm) * (K - T) + R - N) / 16 < 0.26 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hJl) (show (0:ℝ) ≤ 1 - lm by linarith),
      mul_nonneg (show (0:ℝ) ≤ 1 - lm by linarith) hT.le, mul_nonneg hJ (show (0:ℝ) ≤ 1 - lm by linarith)]
  · nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - lm by linarith) (sub_nonneg.2 hK'),
      mul_nonneg (show (0:ℝ) ≤ 1 - lm by linarith) hK.le, mul_nonneg (show (0:ℝ) ≤ lm by linarith) hJ, mul_nonneg (show (0:ℝ) ≤ 1 - lm by linarith) hT.le]

/-- `4P + 0.21 < A < 4.4` (peso.py: "A"), `A = 5(1-λ)K + 4P + 5/16 - μ/D`, `D ∈ [2.56, 3.84]`. -/
theorem m_A (lm K P mu' D : ℝ) (hlm : (0.52:ℝ) ≤ lm) (hlm' : lm < 0.744) (hK : 0 < K)
    (hK' : K ≤ 1) (hP : P ≤ 0.41) (_hP0 : 0 ≤ P) (hmu : -0.076 < mu') (hmu' : mu' < 0.26)
    (hD : (2.56:ℝ) ≤ D) :
    4 * P + 0.21 < 5 * (1 - lm) * K + 4 * P + 5 / 16 - mu' / D ∧
      5 * (1 - lm) * K + 4 * P + 5 / 16 - mu' / D < 4.4 := by
  have hD0 : 0 < D := by linarith
  have h1 : mu' / D < 0.26 / 2.56 := by
    rw [div_lt_div_iff₀ hD0 (by norm_num)]; nlinarith
  have h2 : -0.076 / 2.56 ≤ mu' / D := by
    rw [div_le_div_iff₀ (by norm_num) hD0]; nlinarith
  have h3 : 0 ≤ 5 * (1 - lm) * K := by
    have : 0 ≤ 1 - lm := by linarith
    positivity
  have h4 : 5 * (1 - lm) * K ≤ 5 * (1 - 0.52) := by nlinarith
  constructor <;> nlinarith

/-- `Y > 0` (peso.py: "Y"): `Y = λ(20B+I)/v - 5/2 + μ/(8D)`, with `20B + I ≥ 20u - 6.21`,
`u ≥ 4.16`, `0 < v ≤ 11.53`, `λ ≥ 0.52`, `μ > -0.076`, `D ≥ 2.56`. -/
theorem m_Y (lm BI v mu' D : ℝ) (hlm : (0.52:ℝ) ≤ lm) (hBI : (76.99:ℝ) ≤ BI) (hv : 0 < v)
    (hv' : v ≤ 11.53) (hmu : -0.076 < mu') (hD : (2.56:ℝ) ≤ D) :
    0 < lm * BI / v - 5 / 2 + mu' / (8 * D) := by
  have hD0 : 0 < D := by linarith
  have h1 : -0.076 / (8 * 2.56) ≤ mu' / (8 * D) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have h2 : (2.51:ℝ) < lm * BI / v := by
    rw [lt_div_iff₀ hv]; nlinarith
  linarith [show (-0.076:ℝ) / (8 * 2.56) > -0.0038 by norm_num]

/-- `W ≥ 0.35 I` (peso.py: "W,Z"): `v_i ≥ v̄ - 0.08`, `I_i ≥ 0`, `v̄ ≥ 1.28`, `B ≥ 0`, `e ≥ 0`. -/
theorem m_W (v1 v2 I1 I2 B e : ℝ) (hI1 : 0 ≤ I1) (hI2 : 0 ≤ I2) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hv : (1.28:ℝ) ≤ (v1 + v2) / 2) (h1 : (v1 + v2) / 2 - 0.08 ≤ v1)
    (h2 : (v1 + v2) / 2 - 0.08 ≤ v2) :
    0.35 * ((I1 + I2) / 2) ≤ 3 * ((v1 * I1 + v2 * I2) / 2) / (8 * ((v1 + v2) / 2)) + 5 * B * e := by
  have hv0 : 0 < (v1 + v2) / 2 := by linarith
  have hnum : ((v1 + v2) / 2 - 0.08) * ((I1 + I2) / 2) ≤ (v1 * I1 + v2 * I2) / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hI1, mul_nonneg (sub_nonneg.2 h2) hI2]
  have h3 : 0.35 * ((I1 + I2) / 2) ≤ 3 * ((v1 * I1 + v2 * I2) / 2) / (8 * ((v1 + v2) / 2)) := by
    rw [le_div_iff₀ (by positivity)]
    have hI : 0 ≤ (I1 + I2) / 2 := by linarith
    nlinarith [mul_nonneg hI (show (0:ℝ) ≤ (v1 + v2) / 2 - 1.28 by linarith)]
  have : 0 ≤ 5 * B * e := by positivity
  linarith

/-! ### The determinant -/

/-- `XZ ≥ 1.225A - 1.5Aρ - 40λρ - 100λe + 48λρ²` (cotasactivas.tex, lines 117-118):
`X = A - 32λρ - 80λe`, `Z = 5/4 - 3ρ/2 - 45e/4`, `ρ ≥ 0`, `0 ≤ e ≤ 0.0022`, `A > 0`, `λ ≥ 0`. -/
theorem m_XZ (A lm ρ e : ℝ) (hA : 0 < A) (hlm : 0 ≤ lm) (hρ : 0 ≤ ρ) (he : 0 ≤ e)
    (he' : e ≤ 0.0022) :
    1.225 * A - 3 / 2 * A * ρ - 40 * lm * ρ - 100 * lm * e + 48 * lm * ρ ^ 2 ≤
      (A - 32 * lm * ρ - 80 * lm * e) * (5 / 4 - 3 * ρ / 2 - 45 * e / 4) := by
  have h1 : 0 ≤ lm * ρ * e := by positivity
  have h2 : 0 ≤ lm * e ^ 2 := by positivity
  nlinarith [mul_nonneg hA.le (sub_nonneg.2 he')]

/-- Completing squares: `1.225A - 1.5Aρ + 48λρ² ≥ 1.12A` for `λ ≥ 0.52`, `0 < A < 4.4`
(peso.py: "square"). -/
theorem m_cuadrado (A lm ρ : ℝ) (hA : 0 < A) (hA' : A < 4.4) (hlm : (0.52:ℝ) ≤ lm) :
    1.12 * A ≤ 1.225 * A - 3 / 2 * A * ρ + 48 * lm * ρ ^ 2 := by
  have hl : 0 < lm := by linarith
  have : 0 ≤ lm * (ρ - A / (64 * lm)) ^ 2 := by positivity
  have e : lm * (ρ - A / (64 * lm)) ^ 2 = lm * ρ ^ 2 - A * ρ / 32 + A ^ 2 / (4096 * lm) := by
    field_simp; ring
  have h2 : A ^ 2 / (4096 * lm) ≤ 0.0021 * A := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hA.le (sub_nonneg.2 hlm)]
  nlinarith

/-- Bound on `E` (peso.py: "E"): `E = 0.35 I(20B+I) - 40g - 100δ² > (19.5u - 43)P` with `I = 8P + a`,
`a ∈ [0, P/2]`, `20B+I ≥ 20u-6.21`, `g ≤ (u+0.027)P + 1.015a`, `100δ² ≤ 2.2P`,
`4.16 ≤ u ≤ 5.44`, `P > 0` (cotasactivas.tex, lines 122-129). -/
theorem m_E (u P a B I g δ : ℝ) (_hu : (4.16:ℝ) ≤ u) (hu' : u ≤ 5.44) (hP : 0 < P) (ha : 0 ≤ a)
    (ha' : a ≤ P / 2) (hI : I = 8 * P + a) (hBI : 20 * u - 6.21 ≤ 20 * B + I)
    (hg : g ≤ (u + 0.027) * P + 1.015 * a) (hδ : 100 * δ ^ 2 ≤ 2.2 * P) :
    (19.5 * u - 43) * P < 0.35 * I * (20 * B + I) - 40 * g - 100 * δ ^ 2 := by
  have hI0 : 0 ≤ I := by rw [hI]; linarith
  have h1 : 0.35 * I * (20 * u - 6.21) ≤ 0.35 * I * (20 * B + I) :=
    mul_le_mul_of_nonneg_left hBI (by positivity)
  subst hI
  nlinarith [mul_nonneg (sub_nonneg.2 ha') (show (0:ℝ) ≤ 42.77 - 7 * u by linarith), mul_pos hP hP,
    mul_nonneg hP.le (show (0:ℝ) ≤ u - 4.16 by linarith)]

/-- `100δ² ≤ 2.2P` (cotasactivas.tex, lines 125-127): `|δ| < 0.053`, `5|δ| ≤ 2(P+N)`,
`P ≥ 0.05`, `0 ≤ N ≤ 0.0016`. -/
theorem m_d2 (δ P N : ℝ) (hδ : |δ| < 0.053) (h5 : 5 * |δ| ≤ 2 * (P + N)) (hP : (0.05:ℝ) ≤ P)
    (_hN : 0 ≤ N) (hN' : N ≤ 0.0016) : 100 * δ ^ 2 ≤ 2.2 * P := by
  have e : δ ^ 2 = |δ| * |δ| := by rw [← sq, sq_abs]
  have h1 : |δ| * |δ| ≤ 0.053 * |δ| := mul_le_mul_of_nonneg_right hδ.le (abs_nonneg _)
  have h2 : 0.053 * (5 * |δ|) ≤ 0.053 * (2 * (P + N)) := mul_le_mul_of_nonneg_left h5 (by norm_num)
  rw [e]
  nlinarith

/-- `g ≤ (u+0.027)P + 1.015a`: `g = ūP̄ + δΔP/4 + ⟨Ha⟩ - ⟨NR⟩` with `|Δu| < 0.053`, `|ΔP| ≤ 2P̄`,
`⟨Ha⟩ = ā + ΔHΔa/4`, `|ΔH| < 0.03`, `|Δa| ≤ 2ā`, `⟨NR⟩ ≥ 0`
(cotasactivas.tex, line 124). `g_ = ūP̄ + δ ΔP/4 + (ā + ΔH Δa/4) - nr`. -/
theorem m_g (u P a δ dP dH da nr g : ℝ) (hP : 0 ≤ P) (_ha : 0 ≤ a) (hδ : |δ| < 0.053)
    (hdP : |dP| ≤ 2 * P) (hdH : |dH| < 0.03) (hda : |da| ≤ 2 * a) (hnr : 0 ≤ nr)
    (hg : g = u * P + δ * dP / 4 + (a + dH * da / 4) - nr) :
    g ≤ (u + 0.027) * P + 1.015 * a := by
  have h1 : |δ * dP| ≤ 0.053 * (2 * P) := by
    rw [abs_mul]; exact mul_le_mul hδ.le hdP (abs_nonneg _) (by norm_num)
  have h2 : |dH * da| ≤ 0.03 * (2 * a) := by
    rw [abs_mul]; exact mul_le_mul hdH.le hda (abs_nonneg _) (by norm_num)
  have h1' := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).2
  rw [hg]; nlinarith

/-- `λ(19.5u - 43) > 2.7 (8(u-4) + 0.001)` for `u ∈ [4.16, 5.44]` with `λ ≥ 0.52`
(cotasactivas.tex, line 131; peso.py: "linear bound"). -/
theorem m_lineal (u lm : ℝ) (hu : (4.16:ℝ) ≤ u) (hu' : u ≤ 5.44) (hlm : (0.52:ℝ) ≤ lm) :
    2.7 * (8 * (u - 4) + 0.001) < lm * (19.5 * u - 43) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hlm) (show (0:ℝ) ≤ 19.5 * u - 43 by linarith)]

/-- `λE/v > 2.7P` from `E > (19.5u-43)P`, `v ≤ 8(u-4) + 0.001` and `m_lineal`. -/
theorem m_lE (u lm P E v : ℝ) (hu : (4.16:ℝ) ≤ u) (hu' : u ≤ 5.44) (hlm : (0.52:ℝ) ≤ lm)
    (hP : 0 < P) (hE : (19.5 * u - 43) * P < E) (hv : 0 < v) (hv' : v ≤ 8 * (u - 4) + 0.001) :
    2.7 * P < lm * E / v := by
  rw [lt_div_iff₀ hv]
  have h1 := m_lineal u lm hu hu' hlm
  nlinarith [mul_pos hP hv, mul_le_mul_of_nonneg_left hv' (show (0:ℝ) ≤ 2.7 * P by positivity),
    mul_pos hP (show (0:ℝ) < lm * (19.5 * u - 43) - 2.7 * (8 * (u - 4) + 0.001) by linarith),
    mul_nonneg (show (0:ℝ) ≤ lm by linarith) (sub_nonneg.2 hE.le)]

/-- Final step (cotasactivas.tex, line 134; peso.py: "determinant"):
`1.12(4P+0.21) - 0.35·2.51·8.5P + 2.7P > 0.1` for `P ∈ [0.05, 0.41]`. -/
theorem m_final (P : ℝ) (_hP : (0.05:ℝ) ≤ P) (hP' : P ≤ 0.41) :
    0.1 < 1.12 * (4 * P + 0.21) - 0.35 * 2.51 * (8.5 * P) + 2.7 * P := by
  linarith

/-- Assembly of the bound on the determinant from the previous pieces:
`XZ + YW > 0.1`, with `Y ≥ λ(20B+I)/v - 2.51`, `Y ≥ 0`, `W ≥ 0.35I`, `I ≤ 8.5 P`, `I ≥ 0`
(cotasactivas.tex, lines 116-134). The hypotheses `hX, hZ` are the definitions of `X, Z`. -/
theorem m_det (X Y W Z A lm ρ e I BI v P E : ℝ) (hX : X = A - 32 * lm * ρ - 80 * lm * e)
    (hZ : Z = 5 / 4 - 3 * ρ / 2 - 45 * e / 4) (hA : 4 * P + 0.21 < A) (hA' : A < 4.4)
    (hlm : (0.52:ℝ) ≤ lm) (hρ : 0 ≤ ρ) (he : 0 ≤ e) (he' : e ≤ 0.0022) (hv : 0 < v)
    (hY : lm * BI / v - 2.51 ≤ Y) (hY0 : 0 ≤ Y) (hW : 0.35 * I ≤ W) (hI0 : 0 ≤ I)
    (hI : I ≤ 8.5 * P) (hP : (0.05:ℝ) ≤ P) (hP' : P ≤ 0.41)
    (hE : E = 0.35 * I * BI - 40 * (ρ * v) - 100 * (e * v))
    (hlE : 2.7 * P < lm * E / v) : 0.1 < X * Z + Y * W := by
  have hA0 : 0 < A := by linarith
  have h1 := m_XZ A lm ρ e hA0 (by linarith) hρ he he'
  have h2 := m_cuadrado A lm ρ hA0 hA' hlm
  have h3 : (lm * BI / v - 2.51) * (0.35 * I) ≤ Y * W := by
    calc (lm * BI / v - 2.51) * (0.35 * I) ≤ Y * (0.35 * I) :=
          mul_le_mul_of_nonneg_right hY (by positivity)
      _ ≤ Y * W := mul_le_mul_of_nonneg_left hW hY0
  have h4 : lm * E / v = lm * (0.35 * I * BI) / v - 40 * lm * ρ - 100 * lm * e := by
    rw [hE]; field_simp
  have h5 : lm * (0.35 * I * BI) / v = (lm * BI / v) * (0.35 * I) := by ring
  have h6 := m_final P hP hP'
  rw [hX, hZ]
  nlinarith [mul_le_mul_of_nonneg_left hI (show (0:ℝ) ≤ 0.35 * 2.51 by norm_num)]

end GHUX.Spectral.Peso
