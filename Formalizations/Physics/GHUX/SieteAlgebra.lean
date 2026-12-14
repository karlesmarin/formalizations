/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Tactic

/-!
# Algebra of differences of `th:siete` (GHU X, T9)

Identities of the appendix `app:siete` of the paper, over free real numbers. Everything is proved,
without gaps. The quantities of the text are:
`H = f²`, `u = H(4+t²)`, `J = H²t²`, `(Q,R,N) = H(q²,r²,m²)`, `ℓ = √(QR)`, `S = a+b`, `V = ab`.

* Part A: the Newton recurrence of the ring alone: `d_i`, `n_k`, `W`, with
  `n₉ = 9 S W` (the equation `eq:nueve` is `p₉/9 = S W + 4 b E`).
* Part B: the identities of differences. `Δ` is the difference second minus first and a letter
  without index is the mean of the two candidates (`mn`, `dl`), with the unit chosen so that the
  mean of `H` is one.
* Part C: elimination `ΔR = ρΔH − κΔV` and `ΔH = γΔV`.

The numerical margins are in `SieteMargins.lean`. The link with the physical matrix (that the
traces and the active moments take these values) is a separate gap.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Siete
noncomputable section

/-! ## Part A: the ring alone and the Newton recurrence -/

/-- `P₁ = P'/5` in the variable `x`. -/
def ringP1 (x J : ℝ) : ℝ := x ^ 4 - 12 * J * x ^ 2 + 16 * J ^ 2

/-- `P = x⁵ − 20 J x³ + 80 J² x`. -/
def ringP (x J : ℝ) : ℝ := x ^ 5 - 20 * J * x ^ 3 + 80 * J ^ 2 * x

/-- The polynomial `P − S z P₁ + V{P₁ + (u−4H)(x³ − 8 J x)}` with `x = z² − u`. -/
def ringPoly (z u J H V S : ℝ) : ℝ :=
  ringP (z ^ 2 - u) J - S * z * ringP1 (z ^ 2 - u) J +
    V * (ringP1 (z ^ 2 - u) J + (u - 4 * H) * ((z ^ 2 - u) ^ 3 - 8 * J * (z ^ 2 - u)))

/-- Coefficients `d_i` of `z^(10−i)`. -/
def d1 (S : ℝ) : ℝ := -S
def d2 (u V : ℝ) : ℝ := V - 5 * u
def d3 (u S : ℝ) : ℝ := 4 * S * u
def d4 (u J H V : ℝ) : ℝ := -4 * H * V - 20 * J - 3 * V * u + 10 * u ^ 2
def d5 (u J S : ℝ) : ℝ := 12 * J * S - 6 * S * u ^ 2
def d6 (u J H V : ℝ) : ℝ := 12 * H * V * u - 12 * J * V + 60 * J * u + 3 * V * u ^ 2 - 10 * u ^ 3
def d7 (u J S : ℝ) : ℝ := -24 * J * S * u + 4 * S * u ^ 3
def d8 (u J H V : ℝ) : ℝ :=
  32 * H * J * V - 12 * H * V * u ^ 2 + 80 * J ^ 2 + 16 * J * V * u - 60 * J * u ^ 2 -
    V * u ^ 3 + 5 * u ^ 4
def d9 (u J S : ℝ) : ℝ := -16 * J ^ 2 * S + 12 * J * S * u ^ 2 - S * u ^ 4
/-- The omitted constant of the ring alone: it enters from the tenth order on. -/
def d10 (u J H V : ℝ) : ℝ :=
  -32 * H * J * V * u + 4 * H * V * u ^ 3 + 16 * J ^ 2 * V - 80 * J ^ 2 * u -
    4 * J * V * u ^ 2 + 20 * J * u ^ 3 - u ^ 5

theorem ringPoly_expand (z u J H V S : ℝ) :
    ringPoly z u J H V S =
      z ^ 10 + d1 S * z ^ 9 + d2 u V * z ^ 8 + d3 u S * z ^ 7 + d4 u J H V * z ^ 6 +
        d5 u J S * z ^ 5 + d6 u J H V * z ^ 4 + d7 u J S * z ^ 3 + d8 u J H V * z ^ 2 +
        d9 u J S * z + d10 u J H V := by
  simp only [ringPoly, ringP, ringP1, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10]
  ring

/-- Newton recurrence `n_k = −k d_k − Σ_{i<k} d_i n_{k−i}`. -/
def n1 (S : ℝ) : ℝ := -d1 S
def n2 (u V S : ℝ) : ℝ := -2 * d2 u V - d1 S * n1 S
def n3 (u V S : ℝ) : ℝ := -3 * d3 u S - d1 S * n2 u V S - d2 u V * n1 S
def n4 (u J H V S : ℝ) : ℝ :=
  -4 * d4 u J H V - d1 S * n3 u V S - d2 u V * n2 u V S - d3 u S * n1 S
def n5 (u J H V S : ℝ) : ℝ :=
  -5 * d5 u J S - d1 S * n4 u J H V S - d2 u V * n3 u V S - d3 u S * n2 u V S -
    d4 u J H V * n1 S
def n6 (u J H V S : ℝ) : ℝ :=
  -6 * d6 u J H V - d1 S * n5 u J H V S - d2 u V * n4 u J H V S - d3 u S * n3 u V S -
    d4 u J H V * n2 u V S - d5 u J S * n1 S
def n7 (u J H V S : ℝ) : ℝ :=
  -7 * d7 u J S - d1 S * n6 u J H V S - d2 u V * n5 u J H V S - d3 u S * n4 u J H V S -
    d4 u J H V * n3 u V S - d5 u J S * n2 u V S - d6 u J H V * n1 S
def n8 (u J H V S : ℝ) : ℝ :=
  -8 * d8 u J H V - d1 S * n7 u J H V S - d2 u V * n6 u J H V S - d3 u S * n5 u J H V S -
    d4 u J H V * n4 u J H V S - d5 u J S * n3 u V S - d6 u J H V * n2 u V S -
    d7 u J S * n1 S
def n9 (u J H V S : ℝ) : ℝ :=
  -9 * d9 u J S - d1 S * n8 u J H V S - d2 u V * n7 u J H V S - d3 u S * n6 u J H V S -
    d4 u J H V * n5 u J H V S - d5 u J S * n4 u J H V S - d6 u J H V * n3 u V S -
    d7 u J S * n2 u V S - d8 u J H V * n1 S

/-- The polynomial `W` of the equation `eq:nueve`, with `n₉ = 9 S W`. It is polynomial in
`(u,J,H,V,S)`; the `S` of the denominator cancels. -/
def W (u J H V S : ℝ) : ℝ :=
  16 * H ^ 2 * V ^ 2 + 80 * H * J * V + 4 * H * S ^ 4 * V - 16 * H * S ^ 2 * V ^ 2 +
    20 * H * S ^ 2 * V * u + 12 * H * V ^ 3 - 40 * H * V ^ 2 * u + 24 * H * V * u ^ 2 +
    96 * J ^ 2 + 8 * J * S ^ 4 - 32 * J * S ^ 2 * V + 40 * J * S ^ 2 * u + 24 * J * V ^ 2 -
    84 * J * V * u + 48 * J * u ^ 2 + S ^ 8 / 9 - S ^ 6 * V + S ^ 6 * u + 3 * S ^ 4 * V ^ 2 -
    7 * S ^ 4 * V * u + 3 * S ^ 4 * u ^ 2 - 10 * S ^ 2 * V ^ 3 / 3 + 14 * S ^ 2 * V ^ 2 * u -
    15 * S ^ 2 * V * u ^ 2 + 10 * S ^ 2 * u ^ 3 / 3 + V ^ 4 - 7 * V ^ 3 * u + 15 * V ^ 2 * u ^ 2 -
    10 * V * u ^ 3 + u ^ 4

/-- `n₉ = 9 S W`, also for `S = 0`. -/
theorem n9_eq (u J H V S : ℝ) : n9 u J H V S = 9 * S * W u J H V S := by
  simp only [n9, n8, n7, n6, n5, n4, n3, n2, n1, d1, d2, d3, d4, d5, d6, d7, d8, d9, W]
  ring

/-- Each `d_i` with `i` odd contains `S` as a factor. -/
theorem d_odd_factor (u J S : ℝ) :
    d1 S = S * (-1) ∧ d3 u S = S * (4 * u) ∧ d5 u J S = S * (12 * J - 6 * u ^ 2) ∧
    d7 u J S = S * (-24 * J * u + 4 * u ^ 3) ∧
    d9 u J S = S * (-16 * J ^ 2 + 12 * J * u ^ 2 - u ^ 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [d1, d3, d5, d7, d9] <;> ring

/-- `E = J² Q / H`. -/
def Eterm (J Q H : ℝ) : ℝ := J ^ 2 * Q / H

/-- The normalized equation `eq:nueve`: `p₉/9 = S W + 4 b E`. -/
def nine (S b u J H V Q : ℝ) : ℝ := S * W u J H V S + 4 * b * Eterm J Q H

/-- With `Z_a = Q + H/16`, `E = J²(Z_a/H − 1/16)`. -/
theorem E_eq_Za {J Q H Za : ℝ} (hH : H ≠ 0) (hZ : Za = Q + H / 16) :
    Eterm J Q H = J ^ 2 * (Za / H - 1 / 16) := by
  subst hZ
  simp only [Eterm]
  field_simp
  ring

/-! ## Part B: identities of differences -/

/-- Mean of the two candidates. -/
def mn (x y : ℝ) : ℝ := (x + y) / 2
/-- Diferencia, segundo menos primero. -/
def dl (x y : ℝ) : ℝ := y - x

/-- Rule `Δ(xy) = x̄Δy + ȳΔx`. -/
theorem dl_mul (x1 x2 y1 y2 : ℝ) :
    x2 * y2 - x1 * y1 = mn x1 x2 * dl y1 y2 + mn y1 y2 * dl x1 x2 := by
  simp only [mn, dl]; ring

/-- `ΔJ = Δu − (8−u)ΔH` with `J = H u − 4H²` and mean of `H` equal to one. -/
theorem deltaJ {H1 H2 u1 u2 J1 J2 : ℝ} (hH : mn H1 H2 = 1)
    (h1 : J1 = H1 * u1 - 4 * H1 ^ 2) (h2 : J2 = H2 * u2 - 4 * H2 ^ 2) :
    dl J1 J2 = dl u1 u2 - (8 - mn u1 u2) * dl H1 H2 := by
  have hH2 : H2 = 2 - H1 := by simp only [mn] at hH; linarith
  subst h1 h2 hH2
  simp only [mn, dl]
  ring

/-- `Δu = (ΔV − ΔR)/5` from the common `T = 5u + R − V`. -/
theorem deltaU {u1 u2 R1 R2 V1 V2 : ℝ} (hT : 5 * u1 + R1 - V1 = 5 * u2 + R2 - V2) :
    dl u1 u2 = (dl V1 V2 - dl R1 R2) / 5 := by
  simp only [dl]; linarith

/-- `ΔQ = −ΔH/16` from the common `Z_a = Q + H/16`. -/
theorem deltaQ {Q1 Q2 H1 H2 : ℝ} (h : Q1 + H1 / 16 = Q2 + H2 / 16) :
    dl Q1 Q2 = -dl H1 H2 / 16 := by
  simp only [dl]; linarith

/-- `2ℓΔℓ = QΔR + RΔQ` with `ℓ² = QR`, in quotient form. -/
theorem deltaEll {l1 l2 Q1 Q2 R1 R2 : ℝ} (h1 : l1 ^ 2 = Q1 * R1) (h2 : l2 ^ 2 = Q2 * R2)
    (hl : mn l1 l2 ≠ 0) :
    dl l1 l2 = (mn Q1 Q2 * dl R1 R2 + mn R1 R2 * dl Q1 Q2) / (2 * mn l1 l2) := by
  simp only [mn, dl] at *
  have h2' : 2 * ((l1 + l2) / 2) ≠ 0 := by
    intro h; apply hl; linarith
  rw [eq_div_iff h2']
  linear_combination h2 - h1

/-- Coefficients of the equation `ΔL = 0`. -/
def A1 (Q l : ℝ) : ℝ := 1 / 16 + Q / (2 * l) - Q / 5
/-- Coefficient `B₁`. -/
def B1 (u R l : ℝ) : ℝ := (u - R) / 16 - l + R / (32 * l)

/-- `ΔL = A₁ΔR + QΔV/5 − B₁ΔH` for `L = HR/16 + uQ + Hℓ`. -/
theorem deltaL {H1 H2 u1 u2 Q1 Q2 R1 R2 l1 l2 V1 V2 : ℝ} (hH : mn H1 H2 = 1)
    (hl1 : l1 ^ 2 = Q1 * R1) (hl2 : l2 ^ 2 = Q2 * R2) (hl : mn l1 l2 ≠ 0)
    (hZ : Q1 + H1 / 16 = Q2 + H2 / 16)
    (hT : 5 * u1 + R1 - V1 = 5 * u2 + R2 - V2) :
    (H2 * R2 / 16 + u2 * Q2 + H2 * l2) - (H1 * R1 / 16 + u1 * Q1 + H1 * l1) =
      A1 (mn Q1 Q2) (mn l1 l2) * dl R1 R2 + mn Q1 Q2 * dl V1 V2 / 5 -
        B1 (mn u1 u2) (mn R1 R2) (mn l1 l2) * dl H1 H2 := by
  have e1 := deltaEll hl1 hl2 hl
  have e2 := deltaU hT
  have e3 := deltaQ hZ
  have hH2 : H2 = 2 - H1 := by simp only [mn] at hH; linarith
  rw [e3] at e1
  have key : (H2 * R2 / 16 + u2 * Q2 + H2 * l2) - (H1 * R1 / 16 + u1 * Q1 + H1 * l1) =
      mn H1 H2 * dl R1 R2 / 16 + mn R1 R2 * dl H1 H2 / 16 + mn u1 u2 * dl Q1 Q2 +
      mn Q1 Q2 * dl u1 u2 + mn H1 H2 * dl l1 l2 + mn l1 l2 * dl H1 H2 := by
    simp only [mn, dl]; ring
  rw [key, hH, e1, e2, e3]
  simp only [A1, B1]
  field_simp
  ring

/-! ## Part C: elimination -/

/-- `ρ = B₁/A₁`. -/
def rho (Q u R l : ℝ) : ℝ := B1 u R l / A1 Q l
/-- `κ = Q/(5A₁)`. -/
def kappa (Q l : ℝ) : ℝ := Q / (5 * A1 Q l)

/-- From `ΔL = 0` one gets `ΔR = ρΔH − κΔV`. -/
theorem elim_R {Q u R l dR dH dV : ℝ} (hA : A1 Q l ≠ 0)
    (h : A1 Q l * dR + Q * dV / 5 - B1 u R l * dH = 0) :
    dR = rho Q u R l * dH - kappa Q l * dV := by
  simp only [rho, kappa]
  field_simp
  linear_combination 5 * h

/-- `C = (40 + 2S² − 4V)/5`. -/
def Cc (S V : ℝ) : ℝ := (40 + 2 * S ^ 2 - 4 * V) / 5
/-- `D = 8 − 2u + 2R/5 − 2S² + 2V`. -/
def Dd (u R S V : ℝ) : ℝ := 8 - 2 * u + 2 * R / 5 - 2 * S ^ 2 + 2 * V

/-- `Y = (5u+R)²/5 + 4R²/5 + 40J + 2uS² + (8H−4u−2S²)V + V²`. -/
def Yf (u R J H V S : ℝ) : ℝ :=
  (5 * u + R) ^ 2 / 5 + 4 * R ^ 2 / 5 + 40 * J + 2 * u * S ^ 2 + (8 * H - 4 * u - 2 * S ^ 2) * V +
    V ^ 2

/-- `ΔY = (C+D)ΔV − (C − 8R/5)ΔR − (40(8−u) − 8V)ΔH` with common `S`. -/
theorem deltaY {H1 H2 u1 u2 R1 R2 J1 J2 V1 V2 S : ℝ} (hH : mn H1 H2 = 1)
    (hJ1 : J1 = H1 * u1 - 4 * H1 ^ 2) (hJ2 : J2 = H2 * u2 - 4 * H2 ^ 2)
    (hT : 5 * u1 + R1 - V1 = 5 * u2 + R2 - V2) :
    Yf u2 R2 J2 H2 V2 S - Yf u1 R1 J1 H1 V1 S =
      (Cc S (mn V1 V2) + Dd (mn u1 u2) (mn R1 R2) S (mn V1 V2)) * dl V1 V2 -
        (Cc S (mn V1 V2) - 8 * mn R1 R2 / 5) * dl R1 R2 -
        (40 * (8 - mn u1 u2) - 8 * mn V1 V2) * dl H1 H2 := by
  have hH2 : H2 = 2 - H1 := by simp only [mn] at hH; linarith
  have hu2 : u2 = u1 + (V2 - V1 - R2 + R1) / 5 := by linarith
  subst hJ1 hJ2 hH2 hu2
  simp only [Yf, Cc, Dd, mn, dl]
  ring

/-- `γ`. -/
def gamma (Q u R l S V : ℝ) : ℝ :=
  (Cc S V + Dd u R S V + (Cc S V - 8 * R / 5) * kappa Q l) /
    (40 * (8 - u) - 8 * V + (Cc S V - 8 * R / 5) * rho Q u R l)

/-- From `ΔY = 0` and `ΔR = ρΔH − κΔV` one gets `ΔH = γΔV`. -/
theorem elim_H {Q u R l S V dR dH dV : ℝ}
    (hden : 40 * (8 - u) - 8 * V + (Cc S V - 8 * R / 5) * rho Q u R l ≠ 0)
    (hR : dR = rho Q u R l * dH - kappa Q l * dV)
    (hY : (Cc S V + Dd u R S V) * dV - (Cc S V - 8 * R / 5) * dR -
      (40 * (8 - u) - 8 * V) * dH = 0) :
    dH = gamma Q u R l S V * dV := by
  simp only [gamma]
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  subst hR
  linear_combination -hY

end
end GHUX.Siete
