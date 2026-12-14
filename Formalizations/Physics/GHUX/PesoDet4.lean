/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDet3

/-!
# `XZ + YW > 0.1` and vanishing of `δ, ω` between two points of the box (GHU X, T8)

Assembly of `cotasactivas.tex`, lines 108-141: with the same data, `δ = ω = 0`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

/-- Coefficients of the 2×2 system on two points. -/
noncomputable def Xd (a b : Pt) : ℝ :=
  Xcoef (Acoef (lmA a b) (Kc a b) (mean Pt.P a b) (muA a b) (8 - mean Pt.u a b)) (lmA a b)
    (mean Pt.g a b / mean Pt.v a b) (dif Pt.u a b ^ 2 / mean Pt.v a b)
noncomputable def Yd (a b : Pt) : ℝ :=
  Ycoef (lmA a b) (mean Pt.B a b) (mean Pt.I a b) (mean Pt.v a b) (muA a b) (8 - mean Pt.u a b)
noncomputable def Wd (a b : Pt) : ℝ :=
  Wcoef (vIF (mean Pt.v a b) (mean Pt.I a b) (dif Pt.v a b) (dif Pt.I a b)) (mean Pt.v a b)
    (mean Pt.B a b) (dif Pt.u a b ^ 2 / mean Pt.v a b)
noncomputable def Zd (a b : Pt) : ℝ :=
  Zcoef (mean Pt.g a b / mean Pt.v a b) (dif Pt.u a b ^ 2 / mean Pt.v a b)

namespace Cd
variable {H1 t1 q1 r1 n1 H2 t2 q2 r2 n2 : ℝ} (c : Cd H1 t1 q1 r1 n1 H2 t2 q2 r2 n2)
include c

local notation "PA" => ptOf H1 t1 q1 r1 n1
local notation "PB" => ptOf H2 t2 q2 r2 n2
local notation "mU" => mean Pt.u PA PB
local notation "mR" => mean Pt.R PA PB
local notation "mP" => mean Pt.P PA PB
local notation "mN" => mean Pt.N PA PB
local notation "mL" => mean Pt.l PA PB
local notation "mJ" => mean Pt.J PA PB
local notation "mB" => mean Pt.B PA PB
local notation "mI" => mean Pt.I PA PB
local notation "mG" => mean Pt.g PA PB
local notation "mV" => mean Pt.v PA PB
local notation "dU" => dif Pt.u PA PB
local notation "dV" => dif Pt.v PA PB
local notation "dHH" => dif Pt.H PA PB
local notation "dNN" => dif Pt.N PA PB
local notation "dII" => dif Pt.I PA PB

theorem h5_bd (hP : Pair PA PB) : 5 * |dU| ≤ 2 * (mP + mN) := by
  obtain ⟨hQa, hRa, hNa, hPa, -⟩ := c.nn1
  obtain ⟨hQb, hRb, hNb, hPb, -⟩ := c.nn2
  have hdN' := hP.dN_eq
  have e : (5:ℝ) * |dU| = |5 * dU| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5)]
  rw [e, abs_le]
  simp only [dif, mean, Pt.P] at hdN' ⊢
  constructor <;> linarith

theorem gid : mG = mU * mP + dU * dif Pt.P PA PB / 4
      + ((mL - mJ) + dHH * (dif Pt.l PA PB - dif Pt.J PA PB) / 4)
      - ((PA).N * (PA).R + (PB).N * (PB).R) / 2 := by
  have h1 := c.H1p.ne'
  have h2 := c.H2p.ne'
  have hH2 : H2 = 2 - H1 := by linarith [c.hs]
  simp only [mean, dif, ptOf_g _ _ _ _ _ h1, ptOf_g _ _ _ _ _ h2, ptOf_J _ _ _ _ _ h1,
    ptOf_J _ _ _ _ _ h2]
  simp only [ptOf, Pt.P]
  rw [hH2]; ring

theorem det_gt (hP : Pair PA PB)
    (hdg : dif Pt.g PA PB = dgF mB dU dV)
    (_hdI : dII = dIF mV mB mG mI dU dV) :
    0.1 < Xd PA PB * Zd PA PB + Yd PA PB * Wd PA PB := by
  have hu := c.mb_u
  have hPm := c.mb_P
  have hN := c.mb_N
  have hl := c.mb_l
  have hlP := c.mb_lP
  have hJ0 := c.mb_J0
  have hJl := c.mb_Jl
  have hK := c.K_T
  have hlm := c.lm_bd
  have hmu := c.mu_bd
  have hD := c.D_bd
  have hAb := c.A_bd
  have hvl := c.v_low
  obtain ⟨hω, hdH⟩ := c.omega_bd hP hdg
  have hδ := c.hδ
  have hB := c.hB_mean
  have hv0 : 0 < mV := by linarith
  have hvup : mV ≤ 8 * (mU - 4) + 0.001 := by
    rw [c.v_eq]; have := m_vupp dU dHH hδ; linarith
  have he := m_e dU mV hδ hvl
  have he0 : 0 ≤ dU ^ 2 / mV := by positivity
  obtain ⟨hQa, hRa, hNa, hPa, hga, hIa, hlJa⟩ := c.nn1
  obtain ⟨hQb, hRb, hNb, hPb, hgb, hIb, hlJb⟩ := c.nn2
  have hg0 : 0 ≤ mG := by simp only [mean]; linarith
  have hρ : 0 ≤ mG / mV := div_nonneg hg0 hv0.le
  have hIm : mI = 8 * mP + (mL - mJ) := by simp only [mean, Pt.I]; ring
  have hI0 : 0 ≤ mI := by simp only [mean]; linarith
  have ha0 : 0 ≤ mL - mJ := by linarith
  have hI85 : mI ≤ 8.5 * mP := by rw [hIm]; linarith
  have hBI : 20 * mU - 6.21 ≤ 20 * mB + mI := by rw [hB, hIm]; linarith [hPm.2, hN.2]
  have hBI76 : (76.99:ℝ) ≤ 20 * mB + mI := by linarith [hu.1]
  have hB0 : 0 ≤ mB := by rw [hB]; linarith [hu.1, hPm.2, hN.2]
  have hv11 : mV ≤ 11.53 := by linarith [hu.2]
  have hY0 : 0 < Yd PA PB := by
    unfold Yd Ycoef
    exact m_Y _ (20 * mB + mI) _ _ _ hlm.1 hBI76 hv0 hv11 hmu.1 hD.1
  have hY : lmA PA PB * (20 * mB + mI) / mV - 2.51 ≤ Yd PA PB := by
    unfold Yd Ycoef
    have : -0.01 ≤ muA PA PB / (8 * (8 - mU)) := by
      rw [le_div_iff₀ (by linarith [hD.1])]; linarith [hmu.1, hD.1]
    linarith
  have hW : 0.35 * mI ≤ Wd PA PB := by
    have hvI : vIF mV mI dV dII = ((PA).v * (PA).I + (PB).v * (PB).I) / 2 := by
      simp only [vIF, mean, dif]; ring
    have h1 : ((PA).v + (PB).v) / 2 - 0.08 ≤ (PA).v := by
      have := abs_lt.mp hω; simp only [dif] at this; linarith [this.1, this.2]
    have h2 : ((PA).v + (PB).v) / 2 - 0.08 ≤ (PB).v := by
      have := abs_lt.mp hω; simp only [dif] at this; linarith [this.1, this.2]
    have := m_W (PA).v (PB).v (PA).I (PB).I mB (dU ^ 2 / mV) hIa hIb hB0 he0
      (by simpa only [mean] using hvl) h1 h2
    unfold Wd Wcoef
    rw [hvI]
    simpa only [mean] using this
  -- bound for g
  have hdP : |dif Pt.P PA PB| ≤ 2 * mP := by
    simp only [mean, dif]; rw [abs_le]; constructor <;> linarith
  have hda : |dif Pt.l PA PB - dif Pt.J PA PB| ≤ 2 * (mL - mJ) := by
    simp only [mean, dif]; rw [abs_le]; constructor <;> linarith
  have hnr : 0 ≤ ((PA).N * (PA).R + (PB).N * (PB).R) / 2 := by
    have := mul_nonneg hNa hRa; have := mul_nonneg hNb hRb; linarith
  have hg' := m_g mU mP (mL - mJ) dU (dif Pt.P PA PB) dHH (dif Pt.l PA PB - dif Pt.J PA PB)
    (((PA).N * (PA).R + (PB).N * (PB).R) / 2) mG (by linarith [hPm.1]) ha0 hδ hdP hdH hda hnr c.gid
  have hδ2 := m_d2 dU mP mN hδ (c.h5_bd hP) hPm.1 hN.1 hN.2
  have hmE := m_E mU mP (mL - mJ) mB mI mG dU hu.1 hu.2 (by linarith [hPm.1]) ha0
    (by linarith) hIm hBI hg' hδ2
  have eρ : mG / mV * mV = mG := div_mul_cancel₀ _ hv0.ne'
  have ee : dU ^ 2 / mV * mV = dU ^ 2 := div_mul_cancel₀ _ hv0.ne'
  have hEb : (19.5 * mU - 43) * mP <
      0.35 * mI * (20 * mB + mI) - 40 * (mG / mV * mV) - 100 * (dU ^ 2 / mV * mV) := by
    rw [eρ, ee]; exact hmE
  have hlE := m_lE mU (lmA PA PB) mP
    (0.35 * mI * (20 * mB + mI) - 40 * (mG / mV * mV) - 100 * (dU ^ 2 / mV * mV)) mV hu.1 hu.2
    hlm.1 (by linarith [hPm.1]) hEb hv0 hvup
  exact m_det (Xd PA PB) (Yd PA PB) (Wd PA PB) (Zd PA PB)
    (Acoef (lmA PA PB) (Kc PA PB) mP (muA PA PB) (8 - mU)) (lmA PA PB) (mG / mV) (dU ^ 2 / mV)
    mI (20 * mB + mI) mV mP
    (0.35 * mI * (20 * mB + mI) - 40 * (mG / mV * mV) - 100 * (dU ^ 2 / mV * mV))
    rfl rfl hAb.1 hAb.2 hlm.1 hρ he0 he.le hv0 hY hY0.le hW hI0 hI85 hPm.1 hPm.2 rfl hlE

theorem core (hz : z0 H1 q1 = z0 H2 q2)
    (e5 : m5 H1 t1 q1 r1 n1 = m5 H2 t2 q2 r2 n2) (e4 : m4 H1 t1 q1 r1 n1 = m4 H2 t2 q2 r2 n2)
    (e3 : m3 H1 t1 q1 r1 n1 = m3 H2 t2 q2 r2 n2) (e2 : m2 H1 t1 q1 r1 n1 = m2 H2 t2 q2 r2 n2) :
    dU = 0 ∧ dV = 0 ∧ dHH = 0 ∧ dif Pt.Q PA PB = 0 ∧ dif Pt.R PA PB = 0 ∧ dNN = 0 := by
  have hP := c.pair hz
  obtain ⟨r5, r4, r3, r2⟩ :=
    rels H1 t1 q1 r1 n1 H2 t2 q2 r2 n2 c.H1p.ne' c.H2p.ne' e5 e4 e3 e2
  have hvl := c.v_low
  have hvne : ((PA).v + (PB).v) / 2 ≠ 0 := by
    have : 0 < ((PA).v + (PB).v) / 2 := by simp only [mean] at hvl; linarith
    exact this.ne'
  obtain ⟨hdg, hdI, hrow2⟩ :=
    sys_atoms (PA).u (PB).u (PA).v (PB).v (PA).B (PB).B (PA).g (PB).g (PA).I (PB).I hvne r5 r4 r3 r2
  have hdg' : dif Pt.g PA PB = dgF mB dU dV := hdg
  have hdI' : dII = dIF mV mB mG mI dU dV := hdI
  have hdet := c.det_gt hP hdg' hdI'
  have hK8 : 8 + Kc PA PB ≠ 0 := by
    have := c.K_T.1.1; exact ne_of_gt (by linarith)
  have hD8 : 8 - mU ≠ 0 := by
    have := c.D_bd.1; exact ne_of_gt (by linarith)
  have h1 : Xd PA PB * dU + Yd PA PB * dV = 0 := row1' hP hK8 hD8 hdg' hdI'
  have h2 : -(Wd PA PB) * dU + Zd PA PB * dV = 0 := by
    unfold Wd Zd
    rw [hdI']
    exact hrow2
  obtain ⟨hδ0, hω0⟩ := sistema_nulo _ _ _ _ _ _ (ne_of_gt (lt_trans (by norm_num) hdet)) h1 h2
  have hI0 : dII = 0 := by rw [hdI', hδ0, hω0]; simp [dIF]
  obtain ⟨a1, a2, a3, a4⟩ := hP.anula hδ0 hω0 hI0 hD8 hK8
  exact ⟨hδ0, hω0, a1, a2, a3, a4⟩

end Cd

end GHUX.Spectral.Peso
