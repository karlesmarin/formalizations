/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Ducci IV: the rational arithmetic of the two densities at length 90

The exact arithmetic behind the proposition on the two densities at length `90`: the layer
probability `C_{ρ,m}` and its mean
`D_ρ = Σ_{m ≥ 3} 2^{-m} C_{ρ,m} = (2^{ρ+1}+1)/(2^{ρ+1}(2^{ρ+1}-1))` (two geometric series), the
conditional mean of `ℓ^{-s v_ℓ(u-1)}`, the odd factors of the table by class, the exact densities
`Δ` and `P₉₀`, the exact difference `Δ - P₉₀ = 1293115 / 4209313680441173075314783924518912`, the
mean `367918840520771/2648303097485760` of the table of classes, and the value
`1 - P₉₀/Δ ≈ 2.4576263·10⁻²⁷`. The inputs (ranks, classes, odd factors by class) are taken from the
paper; the necessity of `p ≡ 1 mod 360` and the identification of the densities with these
expressions are not formalized here.

## Main results

* `DucciIVProp90.C_closed`: the layer probability `C_{ρ,m}` in closed form
* `DucciIVProp90.D_hasSum`: `Σ_{m ≥ 3} 2^{-m} C_{ρ,m} = (2^{ρ+1}+1)/(2^{ρ+1}(2^{ρ+1}-1))`
* `DucciIVProp90.mean_hasSum`: the conditional mean of `ℓ^{-s v}` is `(ℓ-1)/(ℓ^{s(a-1)}(ℓ^{s+1}-1))`
* `DucciIVProp90.A_one_three`: the factor `1/34315186290957`
* `DucciIVProp90.A_one_five`: the factor `1/7629394531`
* `DucciIVProp90.A_other_five`: the factor `1/19531`
* `DucciIVProp90.A_other_three`: the factor `1/59049`
* `DucciIVProp90.delta_sub_P90_formula`: `Δ - P₉₀ = (D₈ - D₁₄)/(24 V)`
* `DucciIVProp90.delta_sub_P90`: `Δ - P₉₀ = 1293115 / 4209313680441173075314783924518912`
* `DucciIVProp90.rare_bounds`: `1 - P₉₀/Δ` lies in `[2.45762625, 2.45762635]·10⁻²⁷`
* `DucciIVProp90.clases_mean`: the mean of the table of classes is `367918840520771/2648303097485760`

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; Proposition the proposition on length 90, equations the rarity equation and the equation of the means, and the table of classes.
-/

@[expose] public section

namespace DucciIVProp90

/-- The probability of the layer `m` for the invariant rank `ρ`:
`C_{ρ,m} = (1 + Σ_{t=2}^{m-1} 2^{ρ(t-1)}) / 2^{ρ(m-1)-1}`. -/
def C (ρ m : ℕ) : ℚ :=
  (1 + ∑ t ∈ Finset.Ico 2 m, (2 : ℚ) ^ (ρ * (t - 1))) / 2 ^ (ρ * (m - 1) - 1)

/-- The closed form of the mean `D_ρ`. -/
def Drat (ρ : ℕ) : ℚ := (2 ^ (ρ + 1) + 1) / (2 ^ (ρ + 1) * (2 ^ (ρ + 1) - 1))

/-- The layer probability in closed form, with `s = 2^ρ`: `C_{ρ,n+2} = 2 (s^{n+1}-1) / ((s-1) s^{n+1})`. -/
theorem C_closed (ρ n : ℕ) (hρ : 1 ≤ ρ) :
    C ρ (n + 2) = 2 * (((2 : ℚ) ^ ρ) ^ (n + 1) - 1) / (((2 : ℚ) ^ ρ - 1) * ((2 : ℚ) ^ ρ) ^ (n + 1)) := by
  set s : ℚ := (2 : ℚ) ^ ρ with hs
  have hs1 : 1 < s := by
    rw [hs]; exact one_lt_pow₀ (by norm_num) (by omega)
  have hs0 : s - 1 ≠ 0 := by linarith
  have hsum : ∑ t ∈ Finset.Ico 2 (n + 2), (2 : ℚ) ^ (ρ * (t - 1)) = s * ((s ^ n - 1) / (s - 1)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have : ∀ k ∈ Finset.range (n + 2 - 2), (2 : ℚ) ^ (ρ * (2 + k - 1)) = s * s ^ k := by
      intro k _
      rw [show 2 + k - 1 = k + 1 by omega, pow_mul, pow_succ]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, show n + 2 - 2 = n by omega,
      geom_sum_eq hs1.ne' n]
  have hd : (2 : ℚ) ^ (ρ * (n + 2 - 1) - 1) * 2 = s ^ (n + 1) := by
    have h1 : ρ * (n + 2 - 1) - 1 + 1 = ρ * (n + 1) := by
      have : 1 ≤ ρ * (n + 1) := Nat.mul_pos (by omega) (by omega)
      rw [show n + 2 - 1 = n + 1 by omega]; omega
    calc (2 : ℚ) ^ (ρ * (n + 2 - 1) - 1) * 2 = 2 ^ (ρ * (n + 2 - 1) - 1 + 1) := (pow_succ _ _).symm
      _ = 2 ^ (ρ * (n + 1)) := by rw [h1]
      _ = s ^ (n + 1) := by rw [hs, ← pow_mul]
  have hdpos : (2 : ℚ) ^ (ρ * (n + 2 - 1) - 1) ≠ 0 := by positivity
  unfold C
  rw [hsum]
  set d := (2 : ℚ) ^ (ρ * (n + 2 - 1) - 1) with hdd
  have hsn : s ^ (n + 1) = 2 * d := by linarith
  have hsn' : s * s ^ n = 2 * d := by rw [← pow_succ']; exact hsn
  rw [hsn]
  field_simp
  nlinarith [hsn']

theorem D_hasSum (ρ : ℕ) (hρ : 1 ≤ ρ) :
    HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 3) * ((C ρ (k + 3) : ℚ) : ℝ))
      ((Drat ρ : ℚ) : ℝ) := by
  set s : ℝ := (2 : ℝ) ^ ρ with hs
  have hs1 : 2 ≤ s := by
    rw [hs]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ρ := pow_le_pow_right₀ (by norm_num) hρ
  have hs0 : s - 1 ≠ 0 := by linarith
  have hspos : 0 < s := by linarith
  have h1 : HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ 3 * ((1 : ℝ) / 2) ^ k)
      (((1 : ℝ) / 2) ^ 3 * (1 - 1 / 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h2 : HasSum (fun k : ℕ => (1 / (2 * s)) ^ 3 * (1 / (2 * s)) ^ k)
      ((1 / (2 * s)) ^ 3 * (1 - 1 / (2 * s))⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by
      rw [div_lt_one (by positivity)]; linarith)).mul_left _
  have h3 := (h1.sub (h2.mul_left s)).mul_left (2 / (s - 1))
  convert h3 using 1
  · funext k
    have hC := C_closed ρ (k + 1) hρ
    have hC' : ((C ρ (k + 3) : ℚ) : ℝ) = 2 * (s ^ (k + 2) - 1) / ((s - 1) * s ^ (k + 2)) := by
      rw [show k + 3 = k + 1 + 2 by ring, hC]
      push_cast
      rw [hs]
    rw [hC']
    have : s ^ (k + 2) ≠ 0 := by positivity
    have hk : s ^ k ≠ 0 := by positivity
    have e1 : (1 / (2 * s)) ^ k = (1 / 2) ^ k / s ^ k := by
      rw [show 1 / (2 * s) = (1 / 2) / s by field_simp, div_pow]
    rw [e1]
    field_simp
    ring
  · rw [Drat]
    push_cast
    have h2s : (2 * s - 1) ≠ 0 := by linarith
    have : (2 : ℝ) ^ (ρ + 1) = 2 * s := by rw [hs]; ring
    rw [this]
    field_simp
    ring

/-- The conditional mean of `ℓ^{-s v}` given `v ≥ a = b + 1`, where `v = v_ℓ(u - 1)` has
`P(v = a + j | v ≥ a) = (ℓ - 1)/ℓ^{j+1}`. -/
theorem mean_hasSum (ℓ : ℝ) (hℓ : 1 < ℓ) (s b : ℕ) :
    HasSum (fun j : ℕ => (ℓ - 1) / ℓ ^ (j + 1) * (1 / ℓ ^ (s * (b + 1 + j))))
      ((ℓ - 1) / (ℓ ^ (s * b) * (ℓ ^ (s + 1) - 1))) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hr0 : 0 ≤ 1 / ℓ ^ (s + 1) := by positivity
  have hr1 : 1 / ℓ ^ (s + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ hℓ (by omega)
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((ℓ - 1) / ℓ * (1 / ℓ ^ (s * (b + 1))))
  convert h using 1
  · funext j
    rw [div_pow, one_pow, ← pow_mul]
    field_simp
    ring
  · have : ℓ ^ (s + 1) - 1 ≠ 0 := by
      have := one_lt_pow₀ hℓ (show s + 1 ≠ 0 by omega)
      linarith
    have h2 : (1 - 1 / ℓ ^ (s + 1)) = (ℓ ^ (s + 1) - 1) / ℓ ^ (s + 1) := by
      field_simp
    rw [h2]
    field_simp
    ring

/-- The odd factor `A₃` at `b = 1`: `a = 2`, `s = 14`, `ℓ = 3`. -/
theorem A_one_three : ((3 : ℚ) - 1) / (3 ^ (14 * 1) * (3 ^ (14 + 1) - 1)) = 1 / 34315186290957 := by
  norm_num

/-- The odd factor `A₅` at `b = 1`: `a = 1`, `s = 14`, `ℓ = 5`. -/
theorem A_one_five : ((5 : ℚ) - 1) / (5 ^ (14 * 0) * (5 ^ (14 + 1) - 1)) = 1 / 7629394531 := by
  norm_num

/-- The odd factor `A₅` at `b = 16, 31`: `a = 1`, `s = 6`, `ℓ = 5`. -/
theorem A_other_five : ((5 : ℚ) - 1) / (5 ^ (6 * 0) * (5 ^ (6 + 1) - 1)) = 1 / 19531 := by
  norm_num

/-- The odd factor `A₃` at `b = 16, 31`: `v₃ det = 4·2 + 2·1 = 10`, fixed by the class
(`v₃(u - 1) = 1`, `v₃(u³ - 1) = 2`). -/
theorem A_other_three : (1 : ℚ) / 3 ^ (4 * 2 + 2 * 1) = 1 / 59049 := by norm_num

/-- `U = 59049 · 19531`. -/
def U : ℚ := 59049 * 19531

/-- `V = 34315186290957 · 7629394531`. -/
def V : ℚ := 34315186290957 * 7629394531

/-- `Δ = P(𝓕₉₀)`, from the equation `eq:means`. -/
def Delta : ℚ := (3 + 2 * Drat 6 / U + Drat 8 / V) / 24

/-- `P₉₀ = P(F₉₀)`, from the equation `eq:means`. -/
def P90 : ℚ := (3 + 2 * Drat 6 / U + Drat 14 / V) / 24

theorem delta_sub_P90_formula : Delta - P90 = (Drat 8 - Drat 14) / (24 * V) := by
  unfold Delta P90
  field_simp
  ring

/-- The difference, exactly. -/
theorem delta_sub_P90 :
    Delta - P90 = 1293115 / 4209313680441173075314783924518912 := by
  unfold Delta P90 U V Drat
  norm_num

theorem Delta_pos : 0 < Delta := by
  unfold Delta U V Drat
  norm_num

/-- The conditional probability of keeping only `45` shifts, `1 - P₉₀/Δ`, is
`2.4576263·10⁻²⁷` to the printed precision: it lies in `[2.45762625, 2.45762635]·10⁻²⁷`. -/
theorem rare_bounds :
    (245762625 : ℚ) / 10 ^ 35 ≤ 1 - P90 / Delta ∧ 1 - P90 / Delta ≤ (245762635 : ℚ) / 10 ^ 35 := by
  unfold Delta P90 U V Drat
  constructor <;> norm_num

/-- The frequencies of the table of classes sum to `24`. -/
theorem clases_freq : 3 + 4 + 4 + 2 + 2 + 2 + 1 + 2 + 2 + 1 + 1 = 24 := by norm_num

/-- The mean of the `24` probabilities of the table of classes (`1/r` with the multiplicities
of the table) is `367918840520771/2648303097485760`, the value of `P(F₉ ∩ F₁₅)`. -/
theorem clases_mean :
    (3 / 1 + 4 / 18 + 4 / 54 + 2 / 72 + 2 / 279 + 2 / 837 + 1 / 3627 + 2 / 6480 + 2 / 189783 +
      1 / 303831 + 1 / 622298457 : ℚ) / 24 = 367918840520771 / 2648303097485760 := by
  norm_num

end DucciIVProp90
