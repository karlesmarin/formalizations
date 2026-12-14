/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoAlgebra

/-!
# Link between `phi` and the centred coefficients `C_i` (GHU X, T8)

With `H = f²` free, `ptOf H t q r n` is the point of `Pt` with `u = H(4+t²)`, `(Q,R,N) = H(q²,r²,n)`,
`l = Hqr`. The coefficients `z0, m5, m4, m3, m2` are the components of `phi` (with `H = f²`).
`link_i` proves that `[x^i] F_0(x+u)` (`sh m u i`) agrees with the formulas of `eq:peso-centro`
(`cotasactivas.tex`, lines 26-30). `rels` deduces, for two points with the same data, the four
difference relations of the appendix.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

noncomputable section

/-- Point of `Pt` from coordinates `(H, t, q, r, n)`. -/
def ptOf (H t q r n : ℝ) : Pt := ⟨H, H * (4 + t ^ 2), H * q ^ 2, H * r ^ 2, H * n, H * q * r⟩

def D0 (t q r n : ℝ) : ℝ := (4 + t ^ 2) - 1/16 - (n + (q ^ 2 + r ^ 2))
def F0 (t q r n : ℝ) : ℝ :=
  n * r ^ 2 + q ^ 2 * r ^ 2 - (4 + t ^ 2) * (q ^ 2 + r ^ 2) - q * r - 20 * t ^ 2
def I0 (q r : ℝ) : ℝ := 8 * (q ^ 2 + r ^ 2) + q * r - q ^ 2 * r ^ 2

/-- Components of `phi` with `H = f²`. -/
def z0 (H q : ℝ) : ℝ := H * ((1/4 : ℝ) ^ 2 + q ^ 2)
def m5 (H t q r n : ℝ) : ℝ := H * (D0 t q r n - 6 * (4 + t ^ 2))
def m4 (H t q r n : ℝ) : ℝ :=
  H ^ 2 * (F0 t q r n - 5 * (4 + t ^ 2) * D0 t q r n + 15 * (4 + t ^ 2) ^ 2)
def m3 (H t q r n : ℝ) : ℝ :=
  H ^ 3 * ((-20 * D0 t q r n * t ^ 2 - I0 q r * t ^ 2) - 4 * (4 + t ^ 2) * F0 t q r n
    + 10 * (4 + t ^ 2) ^ 2 * D0 t q r n - 20 * (4 + t ^ 2) ^ 3)
def m2 (H t q r n : ℝ) : ℝ :=
  H ^ 4 * ((-12 * F0 t q r n * t ^ 2 - 160 * (t ^ 2) ^ 2)
    - 3 * (4 + t ^ 2) * (-20 * D0 t q r n * t ^ 2 - I0 q r * t ^ 2)
    + 6 * (4 + t ^ 2) ^ 2 * F0 t q r n - 10 * (4 + t ^ 2) ^ 3 * D0 t q r n
    + 15 * (4 + t ^ 2) ^ 4)

/-- Sequence of coefficients of `F_0` (degrees 2 to 5; those of degree 0 and 1 do not intervene). -/
def mseq (H t q r n : ℝ) : ℕ → ℝ := fun k =>
  if k = 2 then m2 H t q r n else if k = 3 then m3 H t q r n else
  if k = 4 then m4 H t q r n else if k = 5 then m5 H t q r n else 0

/-- Formulas of `eq:peso-centro`. -/
def Cm4 (a : Pt) : ℝ := -a.g - 5 * a.v / 2
def Cm3 (a : Pt) : ℝ := -5 / 2 * a.v * a.B - a.v * a.I / 8
def Cm2 (a : Pt) : ℝ := 5 / 4 * a.v ^ 2 + 3 / 2 * a.v * a.g

theorem ptOf_J (H t q r n : ℝ) (hH : H ≠ 0) : (ptOf H t q r n).J = H * q ^ 2 * r ^ 2 := by
  simp only [Pt.J, ptOf]; field_simp

theorem link5 (H t q r n : ℝ) :
    (ptOf H t q r n).B = sh (mseq H t q r n) (ptOf H t q r n).u 5 := by
  simp [sh, Finset.sum_range_succ, Nat.choose, mseq, ptOf, Pt.B, Pt.P, m5, D0]
  ring

theorem link4 (H t q r n : ℝ) (hH : H ≠ 0) :
    Cm4 (ptOf H t q r n) = sh (mseq H t q r n) (ptOf H t q r n).u 4 := by
  have hJ := ptOf_J H t q r n hH
  simp only [Cm4, Pt.g, Pt.v, Pt.P, hJ]
  simp [sh, Finset.sum_range_succ, Nat.choose, mseq, ptOf, m5, m4, D0, F0,
    ]
  ring

theorem link3 (H t q r n : ℝ) (hH : H ≠ 0) :
    Cm3 (ptOf H t q r n) = sh (mseq H t q r n) (ptOf H t q r n).u 3 := by
  have hJ := ptOf_J H t q r n hH
  simp only [Cm3, Pt.B, Pt.I, Pt.v, Pt.P, hJ]
  simp [sh, Finset.sum_range_succ, Nat.choose, mseq, ptOf, m5, m4, m3, D0, F0,
    I0]
  ring

theorem link2 (H t q r n : ℝ) (hH : H ≠ 0) :
    Cm2 (ptOf H t q r n) = sh (mseq H t q r n) (ptOf H t q r n).u 2 := by
  have hJ := ptOf_J H t q r n hH
  simp only [Cm2, Pt.g, Pt.v, Pt.P, hJ]
  simp [sh, Finset.sum_range_succ, Nat.choose, mseq, ptOf, m5, m4, m3, m2, D0, F0,
    I0]
  ring

/-! ### Difference relations between two points with the same data -/

theorem sh_rels (m : ℕ → ℝ) (ua ub : ℝ) :
    sh m ub 5 - sh m ua 5 = (ub - ua) * 6 ∧
    sh m ub 4 - sh m ua 4 = (ub - ua) * (5 * ((sh m ub 5 + sh m ua 5) / 2)) ∧
    sh m ub 3 - sh m ua 3 = (ub - ua) * (4 * ((sh m ub 4 + sh m ua 4) / 2) - 10 * (ub - ua) ^ 2) ∧
    sh m ub 2 - sh m ua 2 = (ub - ua) * (3 * ((sh m ub 3 + sh m ua 3) / 2)
      - 5 * ((sh m ub 5 + sh m ua 5) / 2) * (ub - ua) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [sh, Finset.sum_range_succ, Nat.choose] <;> ring

/-- Two points with the same data (`m5, m4, m3, m2` equal) satisfy the four relations
`ΔC₅ = 6δ`, `ΔC₄ = 5B̄δ`, `ΔC₃ = (4C̄₄ - 10δ²)δ`, `ΔC₂ = (3C̄₃ - 5B̄δ²)δ`
(`cotasactivas.tex`, lines 47-52), with `C_i` the formulas of `eq:peso-centro`. -/
theorem rels (H1 t1 q1 r1 n1 H2 t2 q2 r2 n2 : ℝ) (h1 : H1 ≠ 0) (h2 : H2 ≠ 0)
    (e5 : m5 H1 t1 q1 r1 n1 = m5 H2 t2 q2 r2 n2) (e4 : m4 H1 t1 q1 r1 n1 = m4 H2 t2 q2 r2 n2)
    (e3 : m3 H1 t1 q1 r1 n1 = m3 H2 t2 q2 r2 n2) (e2 : m2 H1 t1 q1 r1 n1 = m2 H2 t2 q2 r2 n2) :
    let a := ptOf H1 t1 q1 r1 n1
    let b := ptOf H2 t2 q2 r2 n2
    b.B - a.B = (b.u - a.u) * 6 ∧
    Cm4 b - Cm4 a = (b.u - a.u) * (5 * ((b.B + a.B) / 2)) ∧
    Cm3 b - Cm3 a = (b.u - a.u) * (4 * ((Cm4 b + Cm4 a) / 2) - 10 * (b.u - a.u) ^ 2) ∧
    Cm2 b - Cm2 a = (b.u - a.u) * (3 * ((Cm3 b + Cm3 a) / 2)
      - 5 * ((b.B + a.B) / 2) * (b.u - a.u) ^ 2) := by
  intro a b
  have hm : mseq H2 t2 q2 r2 n2 = mseq H1 t1 q1 r1 n1 := by
    funext k; simp only [mseq, e5, e4, e3, e2]
  have la5 : a.B = sh (mseq H1 t1 q1 r1 n1) a.u 5 := link5 H1 t1 q1 r1 n1
  have la4 : Cm4 a = sh (mseq H1 t1 q1 r1 n1) a.u 4 := link4 H1 t1 q1 r1 n1 h1
  have la3 : Cm3 a = sh (mseq H1 t1 q1 r1 n1) a.u 3 := link3 H1 t1 q1 r1 n1 h1
  have la2 : Cm2 a = sh (mseq H1 t1 q1 r1 n1) a.u 2 := link2 H1 t1 q1 r1 n1 h1
  have lb5 : b.B = sh (mseq H1 t1 q1 r1 n1) b.u 5 := by
    have := link5 H2 t2 q2 r2 n2; rw [hm] at this; exact this
  have lb4 : Cm4 b = sh (mseq H1 t1 q1 r1 n1) b.u 4 := by
    have := link4 H2 t2 q2 r2 n2 h2; rw [hm] at this; exact this
  have lb3 : Cm3 b = sh (mseq H1 t1 q1 r1 n1) b.u 3 := by
    have := link3 H2 t2 q2 r2 n2 h2; rw [hm] at this; exact this
  have lb2 : Cm2 b = sh (mseq H1 t1 q1 r1 n1) b.u 2 := by
    have := link2 H2 t2 q2 r2 n2 h2; rw [hm] at this; exact this
  obtain ⟨r5, r4, r3, r2'⟩ := sh_rels (mseq H1 t1 q1 r1 n1) a.u b.u
  rw [la5, la4, la3, la2, lb5, lb4, lb3, lb2]
  exact ⟨r5, r4, r3, r2'⟩

end

end GHUX.Spectral.Peso
