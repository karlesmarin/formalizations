/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Difference identities of the appendix of `lem:peso` (GHU X, T8)

Pure algebra (no bounds) of `paper/cotasactivas.tex`, lines 15-84, mirror of `verificacion/peso.py`
(functions `shifted`): translation of a monic polynomial of degree six between two centres,
centred decomposition (`eq:peso-centro`), product rule on two points with `H` of mean one
(`ΔH, ΔQ, ΔN, Δl, ΔJ, ΔI, Δg`), elimination of `ΔR` with `λ, μ`, rows of the 2×2 system
(`eq:peso-sistema`) and vanishing of the differences if `XZ+YW ≠ 0`.

Everything is proved, with no gaps. The two halves of the argument (exact differences here,
margins in `PesoMargins`) are kept apart.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open Finset

noncomputable section

/-! ### Translation of a monic polynomial of degree six between two centres -/

/-- `[x^i] F(x+a)` for `F = x⁶ + m₅x⁵ + … + m₀` (the coefficients `m 0 … m 5`). -/
def sh (m : ℕ → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range 7, (if j = 6 then 1 else m j) * (j.choose i : ℝ) * a ^ (j - i)

/-- Mean of the coefficients at `u ± δ/2`. -/
def shMid (m : ℕ → ℝ) (δ : ℝ) (i : ℕ) : ℝ := (sh m (δ/2) i + sh m (-δ/2) i) / 2

/-- Difference (second minus first) of the coefficients at `u ± δ/2`. -/
def shDiff (m : ℕ → ℝ) (δ : ℝ) (i : ℕ) : ℝ := sh m (δ/2) i - sh m (-δ/2) i

/-- `ΔC₅ = 6δ` (cotasactivas.tex, line 49). -/
theorem delta_C5 (m : ℕ → ℝ) (δ : ℝ) : shDiff m δ 5 = δ * 6 := by
  simp [shDiff, sh, sum_range_succ, Nat.choose]; ring

/-- `ΔC₄ = 5 B δ` with `B = C₅` the mean. -/
theorem delta_C4 (m : ℕ → ℝ) (δ : ℝ) : shDiff m δ 4 = δ * (5 * shMid m δ 5) := by
  simp [shDiff, shMid, sh, sum_range_succ, Nat.choose]; ring

/-- `ΔC₃ = (4 C₄ - 10 δ²) δ`. -/
theorem delta_C3 (m : ℕ → ℝ) (δ : ℝ) :
    shDiff m δ 3 = δ * (4 * shMid m δ 4 - 10 * δ ^ 2) := by
  simp [shDiff, shMid, sh, sum_range_succ, Nat.choose]; ring

/-- `ΔC₂ = (3 C₃ - 5 B δ²) δ`. -/
theorem delta_C2 (m : ℕ → ℝ) (δ : ℝ) :
    shDiff m δ 2 = δ * (3 * shMid m δ 3 - 5 * shMid m δ 5 * δ ^ 2) := by
  simp [shDiff, shMid, sh, sum_range_succ, Nat.choose]; ring

/-! ### Centred decomposition (`eq:peso-centro`) -/

/-- `eq:base` in free variables: with `U = B + I/8 + L/V`,
`P = x⁵ - 5V x³/2 + 5V² x/4 - F`, `p = P'/5`, the polynomial
`(x+U)P + ((B-U)x - g) p + L (x³ - V x)` has the coefficients of `eq:peso-centro`
(`C₅ = B`, `C₄ = -g-5V/2`, `C₃ = -V(20B+I)/8 = -5VB/2 - VI/8`, `C₂ = 5V²/4+3Vg/2`) and those of
degrees one and zero as indicated. -/
theorem centro (x V B g I L F : ℝ) (hV : V ≠ 0) :
    (x + (B + I/8 + L/V)) * (x^5 - 5*V*x^3/2 + 5*V^2*x/4 - F)
      + ((B - (B + I/8 + L/V)) * x - g) * (x^4 - 3*V*x^2/2 + V^2/4)
      + L * (x^3 - V*x)
    = x^6 + B*x^5 + (-g - 5*V/2)*x^4 + (-5*V*B/2 - V*I/8)*x^3 + (5*V^2/4 + 3*V*g/2)*x^2
      + ((10*B*V^2 - 8*F + I*V^2)/8)*x - (8*B*F*V + F*I*V + 8*F*L + 2*V^3*g)/(8*V) := by
  field_simp
  ring

/-! ### Two points with `H` of mean one -/

/-- Values of a point (physical scale): `H = f²`, `u = H(4+t²)`, `(Q,R,N) = H(q²,r²,m²)`,
`l = √(QR)`. -/
structure Pt where
  H : ℝ
  u : ℝ
  Q : ℝ
  R : ℝ
  N : ℝ
  l : ℝ

namespace Pt

/-- `v = 8H²t² = 8H(u-4H)`. -/
def v (a : Pt) : ℝ := 8 * a.H * (a.u - 4 * a.H)
def P (a : Pt) : ℝ := a.Q + a.R
def J (a : Pt) : ℝ := a.Q * a.R / a.H
def I (a : Pt) : ℝ := 8 * a.P + a.l - a.J
def B (a : Pt) : ℝ := a.u - a.P - a.N - a.H / 16
def g (a : Pt) : ℝ := a.u * a.P + a.H * (a.l - a.J) - a.N * a.R

end Pt

/-- Mean and difference (second minus first) of a function of a point. -/
def mean (f : Pt → ℝ) (a b : Pt) : ℝ := (f a + f b) / 2
def dif (f : Pt → ℝ) (a b : Pt) : ℝ := f b - f a

/-- Hypothesis of two candidates with the same data and unit mass, with `H` of mean one. -/
structure Pair (a b : Pt) : Prop where
  hH : a.H + b.H = 2
  Hpos : 0 < a.H
  Hpos' : 0 < b.H
  lsq : a.l ^ 2 = a.Q * a.R
  lsq' : b.l ^ 2 = b.Q * b.R
  lpos : 0 < a.l
  lpos' : 0 < b.l
  /-- Same `Z_a = Q + H/16`. -/
  hZ : a.Q + a.H / 16 = b.Q + b.H / 16
  /-- Same trace `5u + Z_a + R + N` (with `Z_a` equal, it amounts to `5u + R + N`). -/
  htr : 5 * a.u + a.R + a.N = 5 * b.u + b.R + b.N

/-- Coefficient `K = (1/(2l̄) - 1) Q̄`. -/
def Kc (a b : Pt) : ℝ := (1 / (2 * mean Pt.l a b) - 1) * mean Pt.Q a b
/-- Coefficient `T = (1/(2l̄) - 1) R̄`. -/
def Tc (a b : Pt) : ℝ := (1 / (2 * mean Pt.l a b) - 1) * mean Pt.R a b

namespace Pair
variable {a b : Pt} (h : Pair a b)
include h

private theorem Hb : b.H = 2 - a.H := by linarith [h.hH]

/-- `ΔH · (8 - ū) = δ - ω/8` (that is, `ΔH = (δ-ω/8)/D`). -/
theorem dH_eq : dif Pt.H a b * (8 - mean Pt.u a b) = dif Pt.u a b - dif Pt.v a b / 8 := by
  simp only [dif, mean, Pt.v]
  rw [h.Hb]; ring

/-- `ΔQ = -ΔH/16`. -/
theorem dQ_eq : dif Pt.Q a b = - dif Pt.H a b / 16 := by
  simp only [dif]; linarith [h.hZ]

/-- `ΔN = -5δ - ΔR` (trace). -/
theorem dN_eq : dif Pt.N a b = -5 * dif Pt.u a b - dif Pt.R a b := by
  simp only [dif]; linarith [h.htr]

/-- `Δl · 2 l̄ = Q̄ ΔR + R̄ ΔQ`. -/
theorem dl_eq : dif Pt.l a b * (2 * mean Pt.l a b) =
    mean Pt.Q a b * dif Pt.R a b + mean Pt.R a b * dif Pt.Q a b := by
  simp only [dif, mean]
  linear_combination h.lsq' - h.lsq

/-- `ΔJ = Q̄ΔR + R̄ΔQ - J̄ΔH`. -/
theorem dJ_eq : dif Pt.J a b =
    mean Pt.Q a b * dif Pt.R a b + mean Pt.R a b * dif Pt.Q a b
      - mean Pt.J a b * dif Pt.H a b := by
  have ha := h.Hpos.ne'
  have hb := h.Hpos'.ne'
  simp only [dif, mean, Pt.J]
  rw [h.Hb] at hb ⊢
  field_simp
  ring

/-- Auxiliary datum: `l̄ > 0`. -/
theorem lbar_pos : 0 < mean Pt.l a b := by
  simp only [mean]; linarith [h.lpos, h.lpos']

/-- `ΔI = (8+K)ΔR + {J̄ - (8+T)/16}ΔH` (cotasactivas.tex, line 62). -/
theorem dI_geo : dif Pt.I a b =
    (8 + Kc a b) * dif Pt.R a b + (mean Pt.J a b - (8 + Tc a b) / 16) * dif Pt.H a b := by
  have hl := h.lbar_pos.ne'
  have e1 : dif Pt.I a b = 8 * (dif Pt.Q a b + dif Pt.R a b) + dif Pt.l a b - dif Pt.J a b := by
    simp only [dif, Pt.I, Pt.P]; ring
  have e2 : dif Pt.l a b = (mean Pt.Q a b * dif Pt.R a b + mean Pt.R a b * dif Pt.Q a b)
      / (2 * mean Pt.l a b) := by
    rw [eq_div_iff (by positivity)]; exact h.dl_eq
  rw [e1, e2, h.dJ_eq, h.dQ_eq]
  simp only [Kc, Tc]
  field_simp
  ring

/-- `Δg = (P̄+5R̄)δ + (ū+K+R̄-N̄)ΔR + {l̄ - (ū+T)/16}ΔH` (cotasactivas.tex, line 63). -/
theorem dg_geo : dif Pt.g a b =
    (mean Pt.P a b + 5 * mean Pt.R a b) * dif Pt.u a b
      + (mean Pt.u a b + Kc a b + mean Pt.R a b - mean Pt.N a b) * dif Pt.R a b
      + (mean Pt.l a b - (mean Pt.u a b + Tc a b) / 16) * dif Pt.H a b := by
  have hl := h.lbar_pos.ne'
  have ha := h.Hpos.ne'
  have hb := h.Hpos'.ne'
  have e2 : dif Pt.l a b = (mean Pt.Q a b * dif Pt.R a b + mean Pt.R a b * dif Pt.Q a b)
      / (2 * mean Pt.l a b) := by
    rw [eq_div_iff (by positivity)]; exact h.dl_eq
  have ga : ∀ c : Pt, 0 < c.H → c.g = c.u * c.P + c.H * c.l - c.Q * c.R - c.N * c.R := by
    intro c hc
    simp only [Pt.g, Pt.J]
    field_simp
    ring
  have e3 : dif Pt.g a b =
      mean Pt.u a b * (dif Pt.Q a b + dif Pt.R a b) + mean Pt.P a b * dif Pt.u a b
      + mean Pt.H a b * dif Pt.l a b + mean Pt.l a b * dif Pt.H a b
      - 2 * mean Pt.l a b * dif Pt.l a b - mean Pt.N a b * dif Pt.R a b
      - mean Pt.R a b * dif Pt.N a b := by
    have hm : mean Pt.H a b = 1 := by simp only [mean]; linarith [h.hH]
    have := h.dl_eq
    simp only [dif, mean, Pt.P] at this hm ⊢
    rw [ga a h.Hpos, ga b h.Hpos']
    simp only [Pt.P]
    linear_combination this
  rw [e3]
  have hm : mean Pt.H a b = 1 := by simp only [mean]; linarith [h.hH]
  rw [hm, h.dQ_eq, h.dN_eq]
  have e4 : (1 - 2 * mean Pt.l a b) * dif Pt.l a b =
      Kc a b * dif Pt.R a b + Tc a b * (-dif Pt.H a b / 16) := by
    rw [e2, h.dQ_eq]
    simp only [Kc, Tc]
    field_simp
  simp only [Pt.P, mean] at e4 ⊢
  linear_combination e4

end Pair

/-! ### Elimination of `ΔR` with `λ` and `μ` -/

/-- `λ = (u+K+R-N)/(8+K)`. -/
def lam (u K R N : ℝ) : ℝ := (u + K + R - N) / (8 + K)

/-- `μ = l - λJ + {(1-λ)(K-T) + R - N}/16`. -/
def mu (l J lm K T R N : ℝ) : ℝ := l - lm * J + ((1 - lm) * (K - T) + R - N) / 16

/-- `Δg - λΔI = (P+5R)δ + μΔH` (cotasactivas.tex, line 71), from the two
geometric expressions. -/
theorem eliminacion (dI dg dR dH δ u K T R N P l J : ℝ) (hK : 8 + K ≠ 0)
    (hI : dI = (8 + K) * dR + (J - (8 + T) / 16) * dH)
    (hg : dg = (P + 5 * R) * δ + (u + K + R - N) * dR + (l - (u + T) / 16) * dH) :
    dg - lam u K R N * dI = (P + 5 * R) * δ + mu l J (lam u K R N) K T R N * dH := by
  have hl : lam u K R N * (8 + K) = u + K + R - N := by
    unfold lam; field_simp
  rw [hg, hI]
  unfold mu
  linear_combination (-(dR - dH / 16)) * hl

/-! ### The two rows of the system (`eq:peso-sistema`) -/

/-- `Δg = -5Bδ - (5/2)ω` (from `ΔC₄`). -/
theorem dg_C4 (V B g δ ω dg : ℝ)
    (h : (-(g + dg/2) - 5*(V + ω/2)/2) - (-(g - dg/2) - 5*(V - ω/2)/2) = δ * (5 * B)) :
    dg = -5 * B * δ - 5 * ω / 2 := by
  linarith

/-- `ΔI` from `ΔC₃`: `ΔI = -(40 - 32ρ - 80e)δ - (20B+I)ω/v`, with `ρ = g/v`, `e = δ²/v`
(cotasactivas.tex, line 58). -/
theorem dI_C3 (V B g I δ ω dI : ℝ) (hV : V ≠ 0)
    (h : (-5*(V+ω/2)*(B+3*δ)/2 - (V+ω/2)*(I+dI/2)/8)
        - (-5*(V-ω/2)*(B-3*δ)/2 - (V-ω/2)*(I-dI/2)/8)
        = δ * (4 * (-g - 5*V/2) - 10 * δ^2)) :
    dI = -(40 - 32 * (g/V) - 80 * (δ^2/V)) * δ - (20*B + I) * ω / V := by
  field_simp
  linear_combination (-8 : ℝ) * h

/-- Check of `peso.py` ("difference C3"): the formula for `ΔI` reproduces `ΔC₃`. -/
theorem C3_check (V B g I δ ω : ℝ) (hV : V ≠ 0) :
    let dI := -(40 - 32 * (g/V) - 80 * (δ^2/V)) * δ - (20*B + I) * ω / V
    (-5*(V+ω/2)*(B+3*δ)/2 - (V+ω/2)*(I+dI/2)/8)
        - (-5*(V-ω/2)*(B-3*δ)/2 - (V-ω/2)*(I-dI/2)/8)
        = δ * (4 * (-g - 5*V/2) - 10 * δ^2) := by
  intro dI
  simp only [dI]
  field_simp
  ring

/-- Coefficients of `eq:peso-sistema`. `ρ = g/v`, `e = δ²/v`, `D = 8-u`. -/
def Acoef (lm K P mu' D : ℝ) : ℝ := 5 * (1 - lm) * K + 4 * P + 5/16 - mu' / D
def Xcoef (A lm ρ e : ℝ) : ℝ := A - 32 * lm * ρ - 80 * lm * e
def Ycoef (lm B I v mu' D : ℝ) : ℝ := lm * (20 * B + I) / v - 5/2 + mu' / (8 * D)
def Wcoef (vI v B e : ℝ) : ℝ := 3 * vI / (8 * v) + 5 * B * e
def Zcoef (ρ e : ℝ) : ℝ := 5/4 - 3 * ρ / 2 - 45 * e / 4

/-- First row: `X δ + Y ω = 0` from `Δg - λΔI = (P+5R)δ + μΔH`, the formulas for `Δg`,
`ΔI` by `ΔC₄`, `ΔC₃` and `ΔH = (δ-ω/8)/D` (cotasactivas.tex, lines 71-82). -/
theorem fila1 (u P R N B g I v dg dI dH δ ω lm mu' K D : ℝ) 
    (hB : B = u - P - N - 1/16) (hlm : lm * (8 + K) = u + K + R - N)
    (hdg : dg = -5 * B * δ - 5 * ω / 2)
    (hdI : dI = -(40 - 32 * (g/v) - 80 * (δ^2/v)) * δ - (20*B + I) * ω / v)
    (hdH : dH = (δ - ω/8) / D)
    (E : dg - lm * dI = (P + 5 * R) * δ + mu' * dH) :
    Xcoef (Acoef lm K P mu' D) lm (g/v) (δ^2/v) * δ + Ycoef lm B I v mu' D * ω = 0 := by
  subst hdg hdI hdH hB
  unfold Xcoef Acoef Ycoef
  linear_combination E - 5 * δ * hlm

/-- `Δg` from `ΔC₄`. -/
def dgF (B δ ω : ℝ) : ℝ := -5 * B * δ - 5 * ω / 2
/-- `ΔI` from `ΔC₃`. -/
def dIF (V B g I δ ω : ℝ) : ℝ := -(40 - 32 * (g/V) - 80 * (δ^2/V)) * δ - (20*B + I) * ω / V
/-- Mean of `vI`: `V I + ω ΔI / 4`. -/
def vIF (V I ω dI : ℝ) : ℝ := V * I + ω * dI / 4
/-- Mean `C₃`: `-5 ⟨vB⟩/2 - ⟨vI⟩/8` with `⟨vB⟩ = VB + 3ωδ/2`. -/
def c3midF (V B δ ω vI : ℝ) : ℝ := -5 * (V * B + 3 * ω * δ / 2) / 2 - vI / 8
/-- `ΔC₂` computed from `C₂ = 5v²/4 + 3vg/2` at `u ± δ/2`. -/
def dC2F (V g ω dg : ℝ) : ℝ :=
  (5/4 * (V + ω/2)^2 + 3/2 * (V + ω/2) * (g + dg/2))
    - (5/4 * (V - ω/2)^2 + 3/2 * (V - ω/2) * (g - dg/2))

/-- Second row: check of `peso.py` ("difference C2"):
`ΔC₂ - δ(3C₃ - 5Bδ²) = v (W δ - Z ω)`. -/
theorem fila2_check (V B g I δ ω : ℝ) (hV : V ≠ 0) :
    dC2F V g ω (dgF B δ ω)
        - δ * (3 * c3midF V B δ ω (vIF V I ω (dIF V B g I δ ω)) - 5 * B * δ^2)
      = V * (Wcoef (vIF V I ω (dIF V B g I δ ω)) V B (δ^2/V) * δ
             - Zcoef (g/V) (δ^2/V) * ω) := by
  simp only [dC2F, dgF, dIF, vIF, c3midF, Wcoef, Zcoef]
  field_simp
  ring

/-- Second row as an equation: if `ΔC₂ = δ(3C₃ - 5Bδ²)` then `-W δ + Z ω = 0`. -/
theorem fila2 (V B g I δ ω : ℝ) (hV : V ≠ 0)
    (h : dC2F V g ω (dgF B δ ω)
          = δ * (3 * c3midF V B δ ω (vIF V I ω (dIF V B g I δ ω)) - 5 * B * δ^2)) :
    -(Wcoef (vIF V I ω (dIF V B g I δ ω)) V B (δ^2/V)) * δ + Zcoef (g/V) (δ^2/V) * ω = 0 := by
  have c := fila2_check V B g I δ ω hV
  rw [h, sub_self] at c
  rcases mul_eq_zero.mp c.symm with h0 | h0
  · exact absurd h0 hV
  · linarith

/-! ### Vanishing -/

/-- If `XZ + YW ≠ 0`, the system `X δ + Y ω = 0`, `-W δ + Z ω = 0` forces `δ = ω = 0`
(cotasactivas.tex, line 136). -/
theorem sistema_nulo (X Y W Z δ ω : ℝ) (hdet : X * Z + Y * W ≠ 0)
    (h1 : X * δ + Y * ω = 0) (h2 : -W * δ + Z * ω = 0) : δ = 0 ∧ ω = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show δ * (X * Z + Y * W) = 0 by
      linear_combination Z * h1 - Y * h2)).resolve_right hdet
  · apply (mul_eq_zero.mp (show ω * (X * Z + Y * W) = 0 by
      linear_combination W * h1 + X * h2)).resolve_right hdet

namespace Pair

/-- With `δ = ω = 0` and `ΔI = 0` (which gives `dI_C3`), `ΔH, ΔQ, ΔR, ΔN` vanish
in turn (cotasactivas.tex, line 136). -/
theorem anula {a b : Pt} (h : Pair a b) (hδ : dif Pt.u a b = 0) (hω : dif Pt.v a b = 0)
    (hI0 : dif Pt.I a b = 0)
    (hD : 8 - mean Pt.u a b ≠ 0) (hK : 8 + Kc a b ≠ 0) :
    dif Pt.H a b = 0 ∧ dif Pt.Q a b = 0 ∧ dif Pt.R a b = 0 ∧ dif Pt.N a b = 0 := by
  have hH : dif Pt.H a b = 0 := by
    have := h.dH_eq
    rw [hδ, hω] at this
    simpa [hD] using this
  have hQ : dif Pt.Q a b = 0 := by rw [h.dQ_eq, hH]; ring
  have hR : dif Pt.R a b = 0 := by
    have := h.dI_geo
    rw [hI0, hH] at this
    have h2 : (8 + Kc a b) * dif Pt.R a b = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hK
  refine ⟨hH, hQ, hR, ?_⟩
  rw [h.dN_eq, hδ, hR]; ring

end Pair

end

end GHUX.Spectral.Peso

