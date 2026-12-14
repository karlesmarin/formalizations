/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteAlgebra

/-!
# Margins of `th:siete` (GHU X, T9)

Each numerical margin of the appendix `app:siete` as a lemma of its own with its hypotheses
explicit. The hypotheses are the data of the segment between candidates (`H` of mean one,
`.84 < H_i < 1.16`, `4.16 ≤ u ≤ 5.44`, `S ≤ .00021`, `V < 3·10⁻⁹`, `q/r ≥ 1/5`, etc.). Everything
closes, without gaps, with `linarith`, `nlinarith`, `positivity`, `gcongr` and `norm_num`.

What is NOT here: that `∂W` are the derivatives of `W` and the passage of the mean value theorem
along the segment; the link between the traces and moments of the physical matrix and the
formulas of `SieteAlgebra`; the compactness for the Lipschitz inverse.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

set_option linter.unusedVariables false

namespace GHUX.Siete
noncomputable section

/-! ## Range of the normalized masses -/

/-- `H₁ > .84` and `H₁ < 1.16` from `T/H_i ∈ [20.84 − 2·10⁻⁹, 27.45]` and mean of `H` equal to
one. One uses `cmin·H₂ ≤ T ≤ cmax·H₁`. -/
theorem H_range {H1 H2 T : ℝ} (hsum : H1 + H2 = 2)
    (a1 : (20.84 - 2e-9 : ℝ) * H1 ≤ T) (b1 : T ≤ (27.45 : ℝ) * H1)
    (a2 : (20.84 - 2e-9 : ℝ) * H2 ≤ T) (b2 : T ≤ (27.45 : ℝ) * H2) :
    (0.84 : ℝ) < H1 ∧ H1 < 1.16 := by
  have h2 : H2 = 2 - H1 := by linarith
  subst h2
  constructor <;> norm_num at a1 b1 a2 b2 ⊢ <;> linarith

/-- `u ≤ 6.4` if `H ≤ 1.16` and `t² ≤ 1.44`. -/
theorem u_le {H t : ℝ} (hH0 : 0 ≤ H) (hH : H ≤ 1.16) (ht : t ^ 2 ≤ 1.44) :
    H * (4 + t ^ 2) ≤ 6.4 := by
  nlinarith [sq_nonneg t]

/-- `J ≤ 2` if `H ≤ 1.16` and `t² ≤ 1.44`. -/
theorem J_le {H t : ℝ} (hH0 : 0 ≤ H) (hH : H ≤ 1.16) (ht : t ^ 2 ≤ 1.44) (ht0 : 0 ≤ t ^ 2) :
    H ^ 2 * t ^ 2 ≤ 2 := by
  have h1 : H ^ 2 ≤ 1.16 ^ 2 := by gcongr
  nlinarith

/-- `V_i < 3·10⁻⁹` if `V_i = H_i · αβ·…` with `H_i < 1.16` and `αβ ≤ 2·10⁻⁹`. -/
theorem V_lt {H w : ℝ} (hH : H < 1.16) (hw0 : 0 ≤ w) (hw : w ≤ 2e-9) : H * w < 3e-9 := by
  nlinarith

/-! ## Margins of `A₁, B₁, ρ, κ` -/

/-- `A₁ > .13` with `Q ≤ .16` and `Q/ℓ ≥ 1/5` (written `ℓ/5 ≤ Q`). -/
theorem A1_gt {Q l : ℝ} (hl : 0 < l) (hQl : l / 5 ≤ Q) (hQ : Q ≤ 4 / 25) :
    (13 / 100 : ℝ) < A1 Q l := by
  have h : 1 / 10 ≤ Q / (2 * l) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  unfold A1; linarith

/-- `B₁ > 0` with `u ≥ 4.16`, `R ≤ .25`, `ℓ ≤ .2`. -/
theorem B1_pos {u R l : ℝ} (hu : 104 / 25 ≤ u) (hR0 : 0 ≤ R) (hR : R ≤ 1 / 4)
    (hl : 0 < l) (hl2 : l ≤ 1 / 5) : 0 < B1 u R l := by
  have h : 0 ≤ R / (32 * l) := by positivity
  unfold B1; linarith

/-- `B₁ < .5` with `u ≤ 5.44` and `R/ℓ ≤ 5`. -/
theorem B1_lt {u R l : ℝ} (hu : u ≤ 136 / 25) (hR0 : 0 ≤ R) (hl : 0 < l) (hRl : R ≤ 5 * l) :
    B1 u R l < 1 / 2 := by
  have h : R / (32 * l) ≤ 5 / 32 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  unfold B1; linarith

/-- `0 < ρ < 4`. -/
theorem rho_bounds {Q u R l : ℝ} (hA : (13 / 100 : ℝ) < A1 Q l) (hB0 : 0 < B1 u R l)
    (hB : B1 u R l < 1 / 2) : 0 < rho Q u R l ∧ rho Q u R l < 4 := by
  unfold rho
  have hA0 : 0 < A1 Q l := by linarith
  exact ⟨div_pos hB0 hA0, by rw [div_lt_iff₀ hA0]; linarith⟩

/-- `0 < κ < .25` with `0 < Q ≤ .16`. -/
theorem kappa_bounds {Q l : ℝ} (hQ0 : 0 < Q) (hQ : Q ≤ 4 / 25) (hA : (13 / 100 : ℝ) < A1 Q l) :
    0 < kappa Q l ∧ kappa Q l < 1 / 4 := by
  unfold kappa
  have hA0 : 0 < 5 * A1 Q l := by linarith
  exact ⟨div_pos hQ0 hA0, by rw [div_lt_iff₀ hA0]; linarith⟩

/-! ## Margins of `C, D` -/

theorem S_sq_le {S : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) : S ^ 2 ≤ 441 / 10000000000 := by
  nlinarith

/-- `8 ≤ C < 8.001` with `4V ≤ S²` and `S ≤ .00021`. -/
theorem C_bounds {S V : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) (hV0 : 0 ≤ V) (hV : 4 * V ≤ S ^ 2) :
    (8 : ℝ) ≤ Cc S V ∧ Cc S V < 8.001 := by
  have h := S_sq_le hS0 hS
  unfold Cc
  have : 0 ≤ S ^ 2 := sq_nonneg S
  constructor <;> linarith

/-- `5 < C + D < 8` with `4.16 ≤ u ≤ 5.44`, `0 ≤ R ≤ .25`, `0 ≤ V < 3·10⁻⁹`, `4V ≤ S²`. -/
theorem CD_bounds {S V u R : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) (hV0 : 0 ≤ V)
    (hV : V ≤ 3 / 1000000000) (hVS : 4 * V ≤ S ^ 2) (hu1 : 104 / 25 ≤ u) (hu2 : u ≤ 136 / 25)
    (hR0 : 0 ≤ R) (hR : R ≤ 1 / 4) :
    5 < Cc S V + Dd u R S V ∧ Cc S V + Dd u R S V < 8 := by
  have h := S_sq_le hS0 hS
  have : 0 ≤ S ^ 2 := sq_nonneg S
  unfold Cc Dd
  constructor <;> linarith

/-! ## Margins of `γ` -/

/-- `0 < γ < .1`. -/
theorem gamma_bounds {Q u R l S V : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) (hV0 : 0 ≤ V)
    (hV : V ≤ 3 / 1000000000) (hVS : 4 * V ≤ S ^ 2) (hu1 : 104 / 25 ≤ u) (hu2 : u ≤ 136 / 25)
    (hR0 : 0 ≤ R) (hR : R ≤ 1 / 4) (hρ0 : 0 < rho Q u R l) (hρ : rho Q u R l < 4)
    (hκ0 : 0 < kappa Q l) (hκ : kappa Q l < 1 / 4) :
    0 < gamma Q u R l S V ∧ gamma Q u R l S V < 1 / 10 := by
  obtain ⟨hC1, hC2⟩ := C_bounds hS0 hS hV0 hVS
  obtain ⟨hD1, hD2⟩ := CD_bounds hS0 hS hV0 hV hVS hu1 hu2 hR0 hR
  have hCR0 : 0 ≤ Cc S V - 8 * R / 5 := by linarith
  have hCR1 : Cc S V - 8 * R / 5 ≤ 8.001 := by linarith
  have hk : (Cc S V - 8 * R / 5) * kappa Q l ≤ 8.001 * (1 / 4) :=
    mul_le_mul hCR1 hκ.le hκ0.le (by norm_num)
  have hk0 : 0 ≤ (Cc S V - 8 * R / 5) * kappa Q l := mul_nonneg hCR0 hκ0.le
  have hr0 : 0 ≤ (Cc S V - 8 * R / 5) * rho Q u R l := mul_nonneg hCR0 hρ0.le
  have hnum : 5 < Cc S V + Dd u R S V + (Cc S V - 8 * R / 5) * kappa Q l := by linarith
  have hden : 100 < 40 * (8 - u) - 8 * V + (Cc S V - 8 * R / 5) * rho Q u R l := by
    norm_num at hu2 ⊢; linarith
  unfold gamma
  refine ⟨div_pos (by linarith) (by linarith), ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  norm_num at hk ⊢
  linarith

/-- With `ΔH = γΔV`, `ΔR = ρΔH − κΔV`, `Δu = (ΔV − ΔR)/5` and `ΔJ = Δu − (8−u)ΔH`:
`|ΔR| ≤ .4|ΔV|`, `|Δu| ≤ .28|ΔV|`, `|ΔJ| ≤ .4|ΔV|` and `|ΔH| ≤ .1|ΔV|`. -/
theorem delta_bounds {dV dH dR du dJ ρ κ γ u : ℝ} (hH : dH = γ * dV)
    (hR : dR = ρ * dH - κ * dV) (hu : du = (dV - dR) / 5) (hJ : dJ = du - (8 - u) * dH)
    (hγ0 : 0 < γ) (hγ : γ < 1 / 10) (hρ0 : 0 < ρ) (hρ : ρ < 4) (hκ0 : 0 < κ) (hκ : κ < 1 / 4)
    (hu1 : 104 / 25 ≤ u) (hu2 : u ≤ 136 / 25) :
    |dR| ≤ 2 / 5 * |dV| ∧ |du| ≤ 7 / 25 * |dV| ∧ |dJ| ≤ 2 / 5 * |dV| ∧ |dH| ≤ 1 / 10 * |dV| := by
  have hc1 : ρ * γ < 2 / 5 := by nlinarith
  have hc0 : 0 < ρ * γ := mul_pos hρ0 hγ0
  have e1 : dR = (ρ * γ - κ) * dV := by rw [hR, hH]; ring
  have e2 : du = ((1 - (ρ * γ - κ)) / 5) * dV := by rw [hu, e1]; ring
  have e3 : dJ = ((1 - (ρ * γ - κ)) / 5 - (8 - u) * γ) * dV := by rw [hJ, e2, hH]; ring
  have hg : (8 - u) * γ ≤ 384 / 1000 := by nlinarith
  have hg0 : 0 ≤ (8 - u) * γ := mul_nonneg (by linarith) hγ0.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  · rw [e2, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  · rw [e3, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  · rw [hH, abs_mul, abs_of_pos hγ0]
    exact mul_le_mul_of_nonneg_right hγ.le (abs_nonneg _)

/-! ## Derivatives of `W` -/

/-- `∂W/∂u`. -/
def Wu (u J H V S : ℝ) : ℝ := (4 : ℝ) * u ^ 3 + (10 : ℝ) * u ^ 2 * S ^ 2 + (96 : ℝ) * u * J + (48 : ℝ) * u * H * V + (30 : ℝ) * u * V ^ 2 + (6 : ℝ) * u * S ^ 4 + (40 : ℝ) * J * S ^ 2 + (20 : ℝ) * H * V * S ^ 2 + (14 : ℝ) * V ^ 2 * S ^ 2 + (1 : ℝ) * S ^ 6 - ((30 : ℝ) * u ^ 2 * V + (30 : ℝ) * u * V * S ^ 2 + (84 : ℝ) * J * V + (40 : ℝ) * H * V ^ 2 + (7 : ℝ) * V ^ 3 + (7 : ℝ) * V * S ^ 4)

theorem Wu_eq (u J H V S : ℝ) : Wu u J H V S = 20*H*S^2*V - 40*H*V^2 + 48*H*V*u + 40*J*S^2 - 84*J*V + 96*J*u + S^6 - 7*S^4*V + 6*S^4*u + 14*S^2*V^2 - 30*S^2*V*u + 10*S^2*u^2 - 7*V^3 + 30*V^2*u - 30*V*u^2 + 4*u^3 := by
  unfold Wu; ring

/-- `∂W/∂J`. -/
def WJ (u J H V S : ℝ) : ℝ := (48 : ℝ) * u ^ 2 + (40 : ℝ) * u * S ^ 2 + (192 : ℝ) * J + (80 : ℝ) * H * V + (24 : ℝ) * V ^ 2 + (8 : ℝ) * S ^ 4 - ((84 : ℝ) * u * V + (32 : ℝ) * V * S ^ 2)

theorem WJ_eq (u J H V S : ℝ) : WJ u J H V S = 80*H*V + 192*J + 8*S^4 - 32*S^2*V + 40*S^2*u + 24*V^2 - 84*V*u + 48*u^2 := by
  unfold WJ; ring

/-- `∂W/∂H`. -/
def WH (u J H V S : ℝ) : ℝ := (24 : ℝ) * u ^ 2 * V + (20 : ℝ) * u * V * S ^ 2 + (80 : ℝ) * J * V + (32 : ℝ) * H * V ^ 2 + (12 : ℝ) * V ^ 3 + (4 : ℝ) * V * S ^ 4 - ((40 : ℝ) * u * V ^ 2 + (16 : ℝ) * V ^ 2 * S ^ 2)

theorem WH_eq (u J H V S : ℝ) : WH u J H V S = 32*H*V^2 + 80*J*V + 4*S^4*V - 16*S^2*V^2 + 20*S^2*V*u + 12*V^3 - 40*V^2*u + 24*V*u^2 := by
  unfold WH; ring

/-- `∂W/∂V`. -/
def WV (u J H V S : ℝ) : ℝ := (24 : ℝ) * u ^ 2 * H + (30 : ℝ) * u ^ 2 * V + (20 : ℝ) * u * H * S ^ 2 + (28 : ℝ) * u * V * S ^ 2 + (80 : ℝ) * J * H + (48 : ℝ) * J * V + (32 : ℝ) * H ^ 2 * V + (36 : ℝ) * H * V ^ 2 + (4 : ℝ) * H * S ^ 4 + (4 : ℝ) * V ^ 3 + (6 : ℝ) * V * S ^ 4 - ((10 : ℝ) * u ^ 3 + (15 : ℝ) * u ^ 2 * S ^ 2 + (84 : ℝ) * u * J + (80 : ℝ) * u * H * V + (21 : ℝ) * u * V ^ 2 + (7 : ℝ) * u * S ^ 4 + (32 : ℝ) * J * S ^ 2 + (32 : ℝ) * H * V * S ^ 2 + (10 : ℝ) * V ^ 2 * S ^ 2 + (1 : ℝ) * S ^ 6)

theorem WV_eq (u J H V S : ℝ) : WV u J H V S = 32*H^2*V + 80*H*J + 4*H*S^4 - 32*H*S^2*V + 20*H*S^2*u + 36*H*V^2 - 80*H*V*u + 24*H*u^2 - 32*J*S^2 + 48*J*V - 84*J*u - S^6 + 6*S^4*V - 7*S^4*u - 10*S^2*V^2 + 28*S^2*V*u - 15*S^2*u^2 + 4*V^3 - 21*V^2*u + 30*V*u^2 - 10*u^3 := by
  unfold WV; ring

/-- `|∂W/∂u| < 2300` on the segment: sum of absolute values of the monomials at
`(6.4, 2, 1.16, 3·10⁻⁹, .00021)`. -/
theorem Wu_abs (u J H V S : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 32 / 5) (hJ0 : 0 ≤ J) (hJ : J ≤ 2) (hH0 : 0 ≤ H) (hH : H ≤ 29 / 25) (hV0 : 0 ≤ V) (hV : V ≤ 3 / 1000000000) (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) :
    |Wu u J H V S| < 2300 := by
  have hp : 0 ≤ (4 : ℝ) * u ^ 3 + (10 : ℝ) * u ^ 2 * S ^ 2 + (96 : ℝ) * u * J + (48 : ℝ) * u * H * V + (30 : ℝ) * u * V ^ 2 + (6 : ℝ) * u * S ^ 4 + (40 : ℝ) * J * S ^ 2 + (20 : ℝ) * H * V * S ^ 2 + (14 : ℝ) * V ^ 2 * S ^ 2 + (1 : ℝ) * S ^ 6 := by positivity
  have hn : 0 ≤ (30 : ℝ) * u ^ 2 * V + (30 : ℝ) * u * V * S ^ 2 + (84 : ℝ) * J * V + (40 : ℝ) * H * V ^ 2 + (7 : ℝ) * V ^ 3 + (7 : ℝ) * V * S ^ 4 := by positivity
  have hpm : (4 : ℝ) * u ^ 3 + (10 : ℝ) * u ^ 2 * S ^ 2 + (96 : ℝ) * u * J + (48 : ℝ) * u * H * V + (30 : ℝ) * u * V ^ 2 + (6 : ℝ) * u * S ^ 4 + (40 : ℝ) * J * S ^ 2 + (20 : ℝ) * H * V * S ^ 2 + (14 : ℝ) * V ^ 2 * S ^ 2 + (1 : ℝ) * S ^ 6 ≤
      (4 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 3 + (10 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 * ((21/100000 : ℝ) : ℝ) ^ 2 + (96 : ℝ) * ((32/5 : ℝ) : ℝ) * (2 : ℝ) + (48 : ℝ) * ((32/5 : ℝ) : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (30 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (6 : ℝ) * ((32/5 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4 + (40 : ℝ) * (2 : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (20 : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (14 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 * ((21/100000 : ℝ) : ℝ) ^ 2 + (1 : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 6 := by gcongr
  have hnm : (30 : ℝ) * u ^ 2 * V + (30 : ℝ) * u * V * S ^ 2 + (84 : ℝ) * J * V + (40 : ℝ) * H * V ^ 2 + (7 : ℝ) * V ^ 3 + (7 : ℝ) * V * S ^ 4 ≤
      (30 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 * ((3/1000000000 : ℝ) : ℝ) + (30 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (84 : ℝ) * (2 : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (40 : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (7 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 3 + (7 : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4 := by gcongr
  have hnum : ((4 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 3 + (10 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 * ((21/100000 : ℝ) : ℝ) ^ 2 + (96 : ℝ) * ((32/5 : ℝ) : ℝ) * (2 : ℝ) + (48 : ℝ) * ((32/5 : ℝ) : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (30 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (6 : ℝ) * ((32/5 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4 + (40 : ℝ) * (2 : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (20 : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (14 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 * ((21/100000 : ℝ) : ℝ) ^ 2 + (1 : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 6) + ((30 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 * ((3/1000000000 : ℝ) : ℝ) + (30 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (84 : ℝ) * (2 : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (40 : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (7 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 3 + (7 : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4) < 2300 := by norm_num
  unfold Wu
  rw [abs_lt]
  constructor <;> linarith

/-- `|∂W/∂J| < 2400` on the segment: sum of absolute values of the monomials at
`(6.4, 2, 1.16, 3·10⁻⁹, .00021)`. -/
theorem WJ_abs (u J H V S : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 32 / 5) (hJ0 : 0 ≤ J) (hJ : J ≤ 2) (hH0 : 0 ≤ H) (hH : H ≤ 29 / 25) (hV0 : 0 ≤ V) (hV : V ≤ 3 / 1000000000) (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) :
    |WJ u J H V S| < 2400 := by
  have hp : 0 ≤ (48 : ℝ) * u ^ 2 + (40 : ℝ) * u * S ^ 2 + (192 : ℝ) * J + (80 : ℝ) * H * V + (24 : ℝ) * V ^ 2 + (8 : ℝ) * S ^ 4 := by positivity
  have hn : 0 ≤ (84 : ℝ) * u * V + (32 : ℝ) * V * S ^ 2 := by positivity
  have hpm : (48 : ℝ) * u ^ 2 + (40 : ℝ) * u * S ^ 2 + (192 : ℝ) * J + (80 : ℝ) * H * V + (24 : ℝ) * V ^ 2 + (8 : ℝ) * S ^ 4 ≤
      (48 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 + (40 : ℝ) * ((32/5 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (192 : ℝ) * (2 : ℝ) + (80 : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (24 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (8 : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4 := by gcongr
  have hnm : (84 : ℝ) * u * V + (32 : ℝ) * V * S ^ 2 ≤
      (84 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (32 : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 := by gcongr
  have hnum : ((48 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 + (40 : ℝ) * ((32/5 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (192 : ℝ) * (2 : ℝ) + (80 : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (24 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (8 : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4) + ((84 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (32 : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2) < 2400 := by norm_num
  unfold WJ
  rw [abs_lt]
  constructor <;> linarith

/-- `|∂W/∂H| < 1` on the segment: sum of absolute values of the monomials at
`(6.4, 2, 1.16, 3·10⁻⁹, .00021)`. -/
theorem WH_abs (u J H V S : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 32 / 5) (hJ0 : 0 ≤ J) (hJ : J ≤ 2) (hH0 : 0 ≤ H) (hH : H ≤ 29 / 25) (hV0 : 0 ≤ V) (hV : V ≤ 3 / 1000000000) (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) :
    |WH u J H V S| < 1 := by
  have hp : 0 ≤ (24 : ℝ) * u ^ 2 * V + (20 : ℝ) * u * V * S ^ 2 + (80 : ℝ) * J * V + (32 : ℝ) * H * V ^ 2 + (12 : ℝ) * V ^ 3 + (4 : ℝ) * V * S ^ 4 := by positivity
  have hn : 0 ≤ (40 : ℝ) * u * V ^ 2 + (16 : ℝ) * V ^ 2 * S ^ 2 := by positivity
  have hpm : (24 : ℝ) * u ^ 2 * V + (20 : ℝ) * u * V * S ^ 2 + (80 : ℝ) * J * V + (32 : ℝ) * H * V ^ 2 + (12 : ℝ) * V ^ 3 + (4 : ℝ) * V * S ^ 4 ≤
      (24 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 * ((3/1000000000 : ℝ) : ℝ) + (20 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (80 : ℝ) * (2 : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (32 : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (12 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 3 + (4 : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4 := by gcongr
  have hnm : (40 : ℝ) * u * V ^ 2 + (16 : ℝ) * V ^ 2 * S ^ 2 ≤
      (40 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (16 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 * ((21/100000 : ℝ) : ℝ) ^ 2 := by gcongr
  have hnum : ((24 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 * ((3/1000000000 : ℝ) : ℝ) + (20 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (80 : ℝ) * (2 : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (32 : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (12 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 3 + (4 : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4) + ((40 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (16 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 * ((21/100000 : ℝ) : ℝ) ^ 2) < 1 := by norm_num
  unfold WH
  rw [abs_lt]
  constructor <;> linarith

/-- `|∂W/∂V| < 5100` on the segment: sum of absolute values of the monomials at
`(6.4, 2, 1.16, 3·10⁻⁹, .00021)`. -/
theorem WV_abs (u J H V S : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 32 / 5) (hJ0 : 0 ≤ J) (hJ : J ≤ 2) (hH0 : 0 ≤ H) (hH : H ≤ 29 / 25) (hV0 : 0 ≤ V) (hV : V ≤ 3 / 1000000000) (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) :
    |WV u J H V S| < 5100 := by
  have hp : 0 ≤ (24 : ℝ) * u ^ 2 * H + (30 : ℝ) * u ^ 2 * V + (20 : ℝ) * u * H * S ^ 2 + (28 : ℝ) * u * V * S ^ 2 + (80 : ℝ) * J * H + (48 : ℝ) * J * V + (32 : ℝ) * H ^ 2 * V + (36 : ℝ) * H * V ^ 2 + (4 : ℝ) * H * S ^ 4 + (4 : ℝ) * V ^ 3 + (6 : ℝ) * V * S ^ 4 := by positivity
  have hn : 0 ≤ (10 : ℝ) * u ^ 3 + (15 : ℝ) * u ^ 2 * S ^ 2 + (84 : ℝ) * u * J + (80 : ℝ) * u * H * V + (21 : ℝ) * u * V ^ 2 + (7 : ℝ) * u * S ^ 4 + (32 : ℝ) * J * S ^ 2 + (32 : ℝ) * H * V * S ^ 2 + (10 : ℝ) * V ^ 2 * S ^ 2 + (1 : ℝ) * S ^ 6 := by positivity
  have hpm : (24 : ℝ) * u ^ 2 * H + (30 : ℝ) * u ^ 2 * V + (20 : ℝ) * u * H * S ^ 2 + (28 : ℝ) * u * V * S ^ 2 + (80 : ℝ) * J * H + (48 : ℝ) * J * V + (32 : ℝ) * H ^ 2 * V + (36 : ℝ) * H * V ^ 2 + (4 : ℝ) * H * S ^ 4 + (4 : ℝ) * V ^ 3 + (6 : ℝ) * V * S ^ 4 ≤
      (24 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 * ((29/25 : ℝ) : ℝ) + (30 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 * ((3/1000000000 : ℝ) : ℝ) + (20 : ℝ) * ((32/5 : ℝ) : ℝ) * ((29/25 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (28 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (80 : ℝ) * (2 : ℝ) * ((29/25 : ℝ) : ℝ) + (48 : ℝ) * (2 : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (32 : ℝ) * ((29/25 : ℝ) : ℝ) ^ 2 * ((3/1000000000 : ℝ) : ℝ) + (36 : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (4 : ℝ) * ((29/25 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4 + (4 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 3 + (6 : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4 := by gcongr
  have hnm : (10 : ℝ) * u ^ 3 + (15 : ℝ) * u ^ 2 * S ^ 2 + (84 : ℝ) * u * J + (80 : ℝ) * u * H * V + (21 : ℝ) * u * V ^ 2 + (7 : ℝ) * u * S ^ 4 + (32 : ℝ) * J * S ^ 2 + (32 : ℝ) * H * V * S ^ 2 + (10 : ℝ) * V ^ 2 * S ^ 2 + (1 : ℝ) * S ^ 6 ≤
      (10 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 3 + (15 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 * ((21/100000 : ℝ) : ℝ) ^ 2 + (84 : ℝ) * ((32/5 : ℝ) : ℝ) * (2 : ℝ) + (80 : ℝ) * ((32/5 : ℝ) : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (21 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (7 : ℝ) * ((32/5 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4 + (32 : ℝ) * (2 : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (32 : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (10 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 * ((21/100000 : ℝ) : ℝ) ^ 2 + (1 : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 6 := by gcongr
  have hnum : ((24 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 * ((29/25 : ℝ) : ℝ) + (30 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 * ((3/1000000000 : ℝ) : ℝ) + (20 : ℝ) * ((32/5 : ℝ) : ℝ) * ((29/25 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (28 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (80 : ℝ) * (2 : ℝ) * ((29/25 : ℝ) : ℝ) + (48 : ℝ) * (2 : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (32 : ℝ) * ((29/25 : ℝ) : ℝ) ^ 2 * ((3/1000000000 : ℝ) : ℝ) + (36 : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (4 : ℝ) * ((29/25 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4 + (4 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 3 + (6 : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4) + ((10 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 3 + (15 : ℝ) * ((32/5 : ℝ) : ℝ) ^ 2 * ((21/100000 : ℝ) : ℝ) ^ 2 + (84 : ℝ) * ((32/5 : ℝ) : ℝ) * (2 : ℝ) + (80 : ℝ) * ((32/5 : ℝ) : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) + (21 : ℝ) * ((32/5 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 + (7 : ℝ) * ((32/5 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 4 + (32 : ℝ) * (2 : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (32 : ℝ) * ((29/25 : ℝ) : ℝ) * ((3/1000000000 : ℝ) : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 2 + (10 : ℝ) * ((3/1000000000 : ℝ) : ℝ) ^ 2 * ((21/100000 : ℝ) : ℝ) ^ 2 + (1 : ℝ) * ((21/100000 : ℝ) : ℝ) ^ 6) < 5100 := by norm_num
  unfold WV
  rw [abs_lt]
  constructor <;> linarith

/-! ## Bound of `ΔW` -/

/-- With the four bounds of the partial derivatives and of `Δu, ΔJ, ΔH`, `|ΔW| ≤ 7000|ΔV|`:
`.28·2300 + .4·2400 + .1·1 + 5100 = 6704.1 < 7000`. The mean value
`ΔW = W_u' Δu + W_J' ΔJ + W_H' ΔH + W_V' ΔV` is a hypothesis (mean value gap). -/
theorem deltaW_bound {wu wJ wH wV du dJ dH dV dW : ℝ} (hdW : dW = wu * du + wJ * dJ + wH * dH + wV * dV)
    (hwu : |wu| < 2300) (hwJ : |wJ| < 2400) (hwH : |wH| < 1) (hwV : |wV| < 5100)
    (hdu : |du| ≤ 7 / 25 * |dV|) (hdJ : |dJ| ≤ 2 / 5 * |dV|) (hdH : |dH| ≤ 1 / 10 * |dV|) :
    |dW| ≤ 7000 * |dV| := by
  have t1 : |wu * du| ≤ 2300 * (7 / 25 * |dV|) := by
    rw [abs_mul]; exact mul_le_mul hwu.le hdu (abs_nonneg _) (by norm_num)
  have t2 : |wJ * dJ| ≤ 2400 * (2 / 5 * |dV|) := by
    rw [abs_mul]; exact mul_le_mul hwJ.le hdJ (abs_nonneg _) (by norm_num)
  have t3 : |wH * dH| ≤ 1 * (1 / 10 * |dV|) := by
    rw [abs_mul]; exact mul_le_mul hwH.le hdH (abs_nonneg _) (by norm_num)
  have t4 : |wV * dV| ≤ 5100 * |dV| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hwV.le (abs_nonneg _)
  have h0 := abs_nonneg dV
  calc |dW| ≤ |wu * du| + |wJ * dJ| + |wH * dH| + |wV * dV| := by
        rw [hdW]
        calc _ ≤ |wu * du + wJ * dJ + wH * dH| + |wV * dV| := abs_add_le _ _
          _ ≤ |wu * du + wJ * dJ| + |wH * dH| + |wV * dV| := by gcongr; exact abs_add_le _ _
          _ ≤ _ := by gcongr; exact abs_add_le _ _
    _ ≤ 7000 * |dV| := by linarith

/-! ## Bound of `ΔE` -/

/-- `H₁H₂ ≥ .84` if `H₁ + H₂ = 2` and `.84 < H₁ < 1.16`. -/
theorem HH_ge {H1 H2 : ℝ} (hs : H1 + H2 = 2) (h1 : (0.84 : ℝ) < H1) (h2 : H1 < 1.16) :
    (0.84 : ℝ) ≤ H1 * H2 := by
  have : H2 = 2 - H1 := by linarith
  subst this; norm_num at h1 h2 ⊢; nlinarith

/-- `|Δg| ≤ (.2225/.84)|ΔH|` for `g = Z_a/H − 1/16`, with `0 ≤ Z_a ≤ .2225` common. -/
theorem delta_g {Za H1 H2 : ℝ} (hs : H1 + H2 = 2) (h1 : (0.84 : ℝ) < H1) (h2 : H1 < 1.16)
    (hZ0 : 0 ≤ Za) (hZ : Za ≤ 0.2225) :
    |(Za / H2 - 1 / 16) - (Za / H1 - 1 / 16)| ≤ 0.2225 / 0.84 * |H2 - H1| := by
  have hp := HH_ge hs h1 h2
  have hH1 : 0 < H1 := by linarith
  have hH2 : 0 < H2 := by have : H2 = 2 - H1 := by linarith
                          linarith
  have e : (Za / H2 - 1 / 16) - (Za / H1 - 1 / 16) = Za / (H1 * H2) * (H1 - H2) := by
    field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm H2 H1]
  have : Za / (H1 * H2) ≤ 0.2225 / 0.84 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

/-- `|ΔE| ≤ |ΔV|`, with `E = J² g`: product rule, `0 ≤ J_i ≤ 2`, `0 ≤ g_i ≤ .16`,
`|ΔJ| ≤ .4|ΔV|` and `|Δg| ≤ .1·(.2225/.84)|ΔV|`. -/
theorem delta_E {J1 J2 g1 g2 dV : ℝ} (hJ1 : 0 ≤ J1) (hJ1' : J1 ≤ 2) (hJ2 : 0 ≤ J2)
    (hJ2' : J2 ≤ 2) (hg1 : 0 ≤ g1) (hg1' : g1 ≤ 4 / 25) (hg2 : 0 ≤ g2) (hg2' : g2 ≤ 4 / 25)
    (hdJ : |J2 - J1| ≤ 2 / 5 * |dV|) (hdg : |g2 - g1| ≤ 0.2225 / 0.84 * (1 / 10 * |dV|)) :
    |J2 ^ 2 * g2 - J1 ^ 2 * g1| ≤ |dV| := by
  have e : J2 ^ 2 * g2 - J1 ^ 2 * g1 =
      (J1 ^ 2 + J2 ^ 2) / 2 * (g2 - g1) + (g1 + g2) / 2 * (J1 + J2) * (J2 - J1) := by ring
  have a1 : |(J1 ^ 2 + J2 ^ 2) / 2| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have a2 : |(g1 + g2) / 2 * (J1 + J2)| ≤ 4 / 25 * 4 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have h0 := abs_nonneg dV
  rw [e]
  calc _ ≤ |(J1 ^ 2 + J2 ^ 2) / 2 * (g2 - g1)| + |(g1 + g2) / 2 * (J1 + J2) * (J2 - J1)| :=
        abs_add_le _ _
    _ ≤ 4 * (0.2225 / 0.84 * (1 / 10 * |dV|)) + 4 / 25 * 4 * (2 / 5 * |dV|) := by
        rw [abs_mul, abs_mul]
        gcongr
    _ ≤ |dV| := by norm_num; linarith

/-- `4E ≥ 4·.84⁴·.4⁴·.1² > .0005` for `E = (H²t²)² q²` with `H ≥ .84`, `t ≥ .4`, `q ≥ .1`. -/
theorem E_lower {H t q : ℝ} (hH : (0.84 : ℝ) ≤ H) (ht : (0.4 : ℝ) ≤ t) (hq : (0.1 : ℝ) ≤ q) :
    (0.0005 : ℝ) < 4 * ((H ^ 2 * t ^ 2) ^ 2 * q ^ 2) := by
  have h1 : (0.84 : ℝ) ^ 4 ≤ H ^ 4 := by gcongr
  have h2 : (0.4 : ℝ) ^ 4 ≤ t ^ 4 := by gcongr
  have h3 : (0.1 : ℝ) ^ 2 ≤ q ^ 2 := by gcongr
  have e : (H ^ 2 * t ^ 2) ^ 2 * q ^ 2 = H ^ 4 * t ^ 4 * q ^ 2 := by ring
  rw [e]
  have h4 : (0.84 : ℝ) ^ 4 * 0.4 ^ 4 ≤ H ^ 4 * t ^ 4 := by gcongr
  have h5 : (0.84 : ℝ) ^ 4 * 0.4 ^ 4 * 0.1 ^ 2 ≤ H ^ 4 * t ^ 4 * q ^ 2 := by gcongr
  have : (0.0005 : ℝ) < 4 * ((0.84 : ℝ) ^ 4 * 0.4 ^ 4 * 0.1 ^ 2) := by norm_num
  linarith

/-- Numeric: `7004 S² < .00031 < .0005` with `S ≤ .00021`. -/
theorem upper_small {S : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) :
    7004 * S ^ 2 < 0.00031 := by
  have := S_sq_le hS0 hS
  norm_num at this ⊢; nlinarith

/-! ## The ninth order separates the sites -/

/-- Final conclusion: from `S ΔW + 4(b₂E₂ − b₁E₁) = 0`, `|ΔW| ≤ 7000|ΔV|`, `|ΔE| ≤ |ΔV|`,
`ΔV = (S − 2b̄)Δb`, `0 ≤ b_i ≤ S ≤ .00021` and `4Ē > .0005` it follows that `Δb = 0`. -/
theorem separation {S b1 b2 E1 E2 dW : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000)
    (hb1 : 0 ≤ b1) (hb1' : b1 ≤ S) (hb2 : 0 ≤ b2) (hb2' : b2 ≤ S)
    (hE : (0.0005 : ℝ) < 4 * ((E1 + E2) / 2))
    (hdW : |dW| ≤ 7000 * |(S - b2) * b2 - (S - b1) * b1|)
    (hdE : |E2 - E1| ≤ |(S - b2) * b2 - (S - b1) * b1|)
    (hnine : S * dW + 4 * (b2 * E2 - b1 * E1) = 0) : b1 = b2 := by
  set dV := (S - b2) * b2 - (S - b1) * b1 with hdV
  have hV : |dV| ≤ S * |b2 - b1| := by
    have : dV = (S - (b1 + b2)) * (b2 - b1) := by rw [hdV]; ring
    rw [this, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith
  have e : 4 * (b2 * E2 - b1 * E1) = 4 * ((b1 + b2) / 2) * (E2 - E1) + 4 * ((E1 + E2) / 2) * (b2 - b1) := by
    ring
  have h1 : |4 * ((E1 + E2) / 2) * (b2 - b1)| ≤ S * |dW| + 4 * S * |dV| := by
    have : 4 * ((E1 + E2) / 2) * (b2 - b1) = -(S * dW) - 4 * ((b1 + b2) / 2) * (E2 - E1) := by
      linarith
    rw [this]
    calc _ ≤ |S * dW| + |4 * ((b1 + b2) / 2) * (E2 - E1)| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_neg]
      _ ≤ S * |dW| + 4 * S * |dV| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hS0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * ((b1 + b2) / 2))]
          have : 4 * ((b1 + b2) / 2) ≤ 4 * S := by linarith
          have h2 : 4 * ((b1 + b2) / 2) * |E2 - E1| ≤ 4 * S * |dV| :=
            mul_le_mul this hdE (abs_nonneg _) (by positivity)
          linarith
  have hS2 := upper_small hS0 hS
  have hb : |b2 - b1| = 0 := by
    by_contra hne
    have hpos : 0 < |b2 - b1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 4 * ((E1 + E2) / 2))] at h1
    have h3 : S * |dW| ≤ S * (7000 * (S * |b2 - b1|)) :=
      mul_le_mul_of_nonneg_left (hdW.trans (by gcongr)) hS0
    have h4 : 4 * S * |dV| ≤ 4 * S * (S * |b2 - b1|) := by gcongr
    have h5 : 4 * ((E1 + E2) / 2) * |b2 - b1| ≤ 7004 * S ^ 2 * |b2 - b1| := by nlinarith
    have h6 : (0.0005 : ℝ) * |b2 - b1| < 4 * ((E1 + E2) / 2) * |b2 - b1| :=
      mul_lt_mul_of_pos_right hE hpos
    have h7 : 7004 * S ^ 2 * |b2 - b1| < 0.0005 * |b2 - b1| :=
      mul_lt_mul_of_pos_right (by linarith) hpos
    linarith
  have := abs_eq_zero.mp hb
  linarith

end
end GHUX.Siete
