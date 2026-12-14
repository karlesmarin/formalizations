/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoTanCore

/-!
# Kernel vectors of the differential of `phi` at `H = 1` (GHU X, T8)

`E0 … E4` are the directional derivatives of the five components of `phi` (expanded with sympy and
checked by `ring` in `tan_vec`). `tan_vec`: if the five vanish at `f = 1` with `m² = n`
inside the box, the direction is zero (`cotasactivas.tex`, lines 138-141).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

noncomputable section

/-- Part 0 of the directional derivative of component 0 of `phi`. -/
def E0_0 (f _t q _r _n df _dt dq _dr _dn : ℝ) : ℝ :=
  2*df*f*q^2 + df*f/8 + 2*dq*f^2*q

/-- Directional derivative of component 0 of `phi` at `(f,t,q,r,n)` with direction `(df,dt,dq,dr,dn)`. -/
def E0 (f t q r n df dt dq dr dn : ℝ) : ℝ :=
  E0_0 f t q r n df dt dq dr dn

/-- Part 0 of the directional derivative of component 1 of `phi`. -/
def E1_0 (f t q r n df dt dq dr dn : ℝ) : ℝ :=
  -2*df*f*n + -2*df*f*q^2 + -2*df*f*r^2 + -10*df*f*t^2 + -321*df*f/8 + -dn*f^2 + -2*dq*f^2*q + -2*dr*f^2*r + -10*dt*f^2*t

/-- Directional derivative of component 1 of `phi` at `(f,t,q,r,n)` with direction `(df,dt,dq,dr,dn)`. -/
def E1 (f t q r n df dt dq dr dn : ℝ) : ℝ :=
  E1_0 f t q r n df dt dq dr dn

/-- Part 0 of the directional derivative of component 2 of `phi`. -/
def E2_0 (f t q r n df _dt _dq _dr _dn : ℝ) : ℝ :=
  4*df*f^3*n*r^2 + 20*df*f^3*n*t^2 + 80*df*f^3*n + 4*df*f^3*q^2*r^2 + 16*df*f^3*q^2*t^2 + 64*df*f^3*q^2 + -4*df*f^3*q*r + 16*df*f^3*r^2*t^2 + 64*df*f^3*r^2 + 40*df*f^3*t^4 + 965*df*f^3*t^2/4 + 645*df*f^3

/-- Part 1 of the directional derivative of component 2 of `phi`. -/
def E2_1 (f t q r n _df _dt dq dr dn : ℝ) : ℝ :=
  dn*f^4*r^2 + 5*dn*f^4*t^2 + 20*dn*f^4 + 2*dq*f^4*q*r^2 + 8*dq*f^4*q*t^2 + 32*dq*f^4*q + -dq*f^4*r + 2*dr*f^4*n*r + 2*dr*f^4*q^2*r + -dr*f^4*q + 8*dr*f^4*r*t^2 + 32*dr*f^4*r

/-- Part 2 of the directional derivative of component 2 of `phi`. -/
def E2_2 (f t q r n _df dt _dq _dr _dn : ℝ) : ℝ :=
  10*dt*f^4*n*t + 8*dt*f^4*q^2*t + 8*dt*f^4*r^2*t + 40*dt*f^4*t^3 + 965*dt*f^4*t/8

/-- Directional derivative of component 2 of `phi` at `(f,t,q,r,n)` with direction `(df,dt,dq,dr,dn)`. -/
def E2 (f t q r n df dt dq dr dn : ℝ) : ℝ :=
  E2_0 f t q r n df dt dq dr dn + E2_1 f t q r n df dt dq dr dn + E2_2 f t q r n df dt dq dr dn

/-- Part 0 of the directional derivative of component 3 of `phi`. -/
def E3_0 (f t q r n df _dt _dq _dr _dn : ℝ) : ℝ :=
  -24*df*f^5*n*r^2*t^2 + -96*df*f^5*n*r^2 + -60*df*f^5*n*t^4 + -360*df*f^5*n*t^2 + -960*df*f^5*n + -18*df*f^5*q^2*r^2*t^2 + -96*df*f^5*q^2*r^2 + -36*df*f^5*q^2*t^4 + -216*df*f^5*q^2*t^2 + -576*df*f^5*q^2 + 18*df*f^5*q*r*t^2 + 96*df*f^5*q*r

/-- Part 1 of the directional derivative of component 3 of `phi`. -/
def E3_1 (f t _q r _n df _dt _dq _dr dn : ℝ) : ℝ :=
  -36*df*f^5*r^2*t^4 + -216*df*f^5*r^2*t^2 + -576*df*f^5*r^2 + -60*df*f^5*t^6 + -1455*df*f^5*t^4/4 + -2925*df*f^5*t^2/2 + -3900*df*f^5 + -4*dn*f^6*r^2*t^2 + -16*dn*f^6*r^2 + -10*dn*f^6*t^4 + -60*dn*f^6*t^2 + -160*dn*f^6

/-- Part 2 of the directional derivative of component 3 of `phi`. -/
def E3_2 (f t q r n _df _dt dq dr _dn : ℝ) : ℝ :=
  -6*dq*f^6*q*r^2*t^2 + -32*dq*f^6*q*r^2 + -12*dq*f^6*q*t^4 + -72*dq*f^6*q*t^2 + -192*dq*f^6*q + 3*dq*f^6*r*t^2 + 16*dq*f^6*r + -8*dr*f^6*n*r*t^2 + -32*dr*f^6*n*r + -6*dr*f^6*q^2*r*t^2 + -32*dr*f^6*q^2*r + 3*dr*f^6*q*t^2

/-- Part 3 of the directional derivative of component 3 of `phi`. -/
def E3_3 (f t q r n _df dt _dq dr _dn : ℝ) : ℝ :=
  16*dr*f^6*q + -12*dr*f^6*r*t^4 + -72*dr*f^6*r*t^2 + -192*dr*f^6*r + -8*dt*f^6*n*r^2*t + -40*dt*f^6*n*t^3 + -120*dt*f^6*n*t + -6*dt*f^6*q^2*r^2*t + -24*dt*f^6*q^2*t^3 + -72*dt*f^6*q^2*t + 6*dt*f^6*q*r*t + -24*dt*f^6*r^2*t^3

/-- Part 4 of the directional derivative of component 3 of `phi`. -/
def E3_4 (f t _q r _n _df dt _dq _dr _dn : ℝ) : ℝ :=
  -72*dt*f^6*r^2*t + -60*dt*f^6*t^5 + -485*dt*f^6*t^3/2 + -975*dt*f^6*t/2

/-- Directional derivative of component 3 of `phi` at `(f,t,q,r,n)` with direction `(df,dt,dq,dr,dn)`. -/
def E3 (f t q r n df dt dq dr dn : ℝ) : ℝ :=
  E3_0 f t q r n df dt dq dr dn + E3_1 f t q r n df dt dq dr dn + E3_2 f t q r n df dt dq dr dn + E3_3 f t q r n df dt dq dr dn + E3_4 f t q r n df dt dq dr dn

/-- Part 0 of the directional derivative of component 4 of `phi`. -/
def E4_0 (f t q r n df _dt _dq _dr _dn : ℝ) : ℝ :=
  48*df*f^7*n*r^2*t^4 + 288*df*f^7*n*r^2*t^2 + 768*df*f^7*n*r^2 + 80*df*f^7*n*t^6 + 480*df*f^7*n*t^4 + 1920*df*f^7*n*t^2 + 5120*df*f^7*n + 24*df*f^7*q^2*r^2*t^4 + 192*df*f^7*q^2*r^2*t^2 + 768*df*f^7*q^2*r^2 + 32*df*f^7*q^2*t^6 + 192*df*f^7*q^2*t^4

/-- Part 1 of the directional derivative of component 4 of `phi`. -/
def E4_1 (f t q r _n df _dt _dq _dr _dn : ℝ) : ℝ :=
  768*df*f^7*q^2*t^2 + 2048*df*f^7*q^2 + -24*df*f^7*q*r*t^4 + -192*df*f^7*q*r*t^2 + -768*df*f^7*q*r + 32*df*f^7*r^2*t^6 + 192*df*f^7*r^2*t^4 + 768*df*f^7*r^2*t^2 + 2048*df*f^7*r^2 + 40*df*f^7*t^8 + 165*df*f^7*t^6 + 670*df*f^7*t^4

/-- Part 2 of the directional derivative of component 4 of `phi`. -/
def E4_2 (f t q r _n df _dt dq _dr dn : ℝ) : ℝ :=
  2680*df*f^7*t^2 + 10560*df*f^7 + 6*dn*f^8*r^2*t^4 + 36*dn*f^8*r^2*t^2 + 96*dn*f^8*r^2 + 10*dn*f^8*t^6 + 60*dn*f^8*t^4 + 240*dn*f^8*t^2 + 640*dn*f^8 + 6*dq*f^8*q*r^2*t^4 + 48*dq*f^8*q*r^2*t^2 + 192*dq*f^8*q*r^2

/-- Part 3 of the directional derivative of component 4 of `phi`. -/
def E4_3 (f t q r n _df _dt dq dr _dn : ℝ) : ℝ :=
  8*dq*f^8*q*t^6 + 48*dq*f^8*q*t^4 + 192*dq*f^8*q*t^2 + 512*dq*f^8*q + -3*dq*f^8*r*t^4 + -24*dq*f^8*r*t^2 + -96*dq*f^8*r + 12*dr*f^8*n*r*t^4 + 72*dr*f^8*n*r*t^2 + 192*dr*f^8*n*r + 6*dr*f^8*q^2*r*t^4 + 48*dr*f^8*q^2*r*t^2

/-- Part 4 of the directional derivative of component 4 of `phi`. -/
def E4_4 (f t q r n _df dt _dq dr _dn : ℝ) : ℝ :=
  192*dr*f^8*q^2*r + -3*dr*f^8*q*t^4 + -24*dr*f^8*q*t^2 + -96*dr*f^8*q + 8*dr*f^8*r*t^6 + 48*dr*f^8*r*t^4 + 192*dr*f^8*r*t^2 + 512*dr*f^8*r + 24*dt*f^8*n*r^2*t^3 + 72*dt*f^8*n*r^2*t + 60*dt*f^8*n*t^5 + 240*dt*f^8*n*t^3

/-- Part 5 of the directional derivative of component 4 of `phi`. -/
def E4_5 (f t q r n _df dt _dq _dr _dn : ℝ) : ℝ :=
  480*dt*f^8*n*t + 12*dt*f^8*q^2*r^2*t^3 + 48*dt*f^8*q^2*r^2*t + 24*dt*f^8*q^2*t^5 + 96*dt*f^8*q^2*t^3 + 192*dt*f^8*q^2*t + -12*dt*f^8*q*r*t^3 + -48*dt*f^8*q*r*t + 24*dt*f^8*r^2*t^5 + 96*dt*f^8*r^2*t^3 + 192*dt*f^8*r^2*t + 40*dt*f^8*t^7

/-- Part 6 of the directional derivative of component 4 of `phi`. -/
def E4_6 (f t _q _r _n _df dt _dq _dr _dn : ℝ) : ℝ :=
  495*dt*f^8*t^5/4 + 335*dt*f^8*t^3 + 670*dt*f^8*t

/-- Directional derivative of component 4 of `phi` at `(f,t,q,r,n)` with direction `(df,dt,dq,dr,dn)`. -/
def E4 (f t q r n df dt dq dr dn : ℝ) : ℝ :=
  E4_0 f t q r n df dt dq dr dn + E4_1 f t q r n df dt dq dr dn + E4_2 f t q r n df dt dq dr dn + E4_3 f t q r n df dt dq dr dn + E4_4 f t q r n df dt dq dr dn + E4_5 f t q r n df dt dq dr dn + E4_6 f t q r n df dt dq dr dn


set_option maxHeartbeats 1000000 in
theorem tan_vec (t q r n dH dt dq dr dn : ℝ) (ht : (2/5:ℝ) ≤ t) (ht' : t ≤ 6/5)
    (hq : (1/10:ℝ) ≤ q) (hq' : q ≤ 2/5) (hr : (1/5:ℝ) ≤ r) (hr' : r ≤ 1/2) (hn : 0 ≤ n)
    (hn' : n ≤ 1/625)
    (k0 : E0 1 t q r n (dH / 2) dt dq dr dn = 0) (k1 : E1 1 t q r n (dH / 2) dt dq dr dn = 0)
    (k2 : E2 1 t q r n (dH / 2) dt dq dr dn = 0) (k3 : E3 1 t q r n (dH / 2) dt dq dr dn = 0)
    (k4 : E4 1 t q r n (dH / 2) dt dq dr dn = 0) :
    dH = 0 ∧ dt = 0 ∧ dq = 0 ∧ dr = 0 ∧ dn = 0 := by
  revert k0 k1 k2 k3 k4
  have hqp : 0 < q := by linarith
  have hrp : 0 < r := by linarith
  have htp : 0 < t := by linarith
  have hqr0 : 0 < q * r := mul_pos hqp hrp
  have hqr : q * r ≤ 1 / 5 := by nlinarith
  have hqr' : q * r < 1 / 2 := by linarith
  have hQl : q ^ 2 ≤ 2 * (q * r) := by
    nlinarith [mul_le_mul_of_nonneg_left (show q ≤ 2 * r by linarith) hqp.le]
  have hRl : r ^ 2 ≤ 5 * (q * r) := by
    nlinarith [mul_le_mul_of_nonneg_left (show r ≤ 5 * q by linarith) hrp.le]
  have hKT := m_KT (q ^ 2) (r ^ 2) (q * r) (by positivity) (by positivity) hqr0 hqr' hQl hRl
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = (1 / (2 * (q * r)) - 1) * q ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = (1 / (2 * (q * r)) - 1) * r ^ 2 := ⟨_, rfl⟩
  rw [← hK_def, ← hT_def] at hKT
  have hu1 : (4.16:ℝ) ≤ 4 + t ^ 2 := by nlinarith
  have hu2 : 4 + t ^ 2 ≤ (5.44:ℝ) := by nlinarith
  have hR1 : (0.04:ℝ) ≤ r ^ 2 := by nlinarith
  have hR2 : r ^ 2 ≤ (0.25:ℝ) := by nlinarith
  have hNn : n ≤ (0.0016:ℝ) := by linarith
  have hNR : n ≤ r ^ 2 := by linarith
  have hlmb := m_lambda (4 + t ^ 2) K (r ^ 2) n hu1 hu2 hKT.1.1 hKT.1.2 hn hNR hR2
  obtain ⟨lm, hlm_def'⟩ : ∃ lm : ℝ, lm = (4 + t ^ 2 + K + r ^ 2 - n) / (8 + K) := ⟨_, rfl⟩
  rw [← hlm_def'] at hlmb
  have hJ0 : 0 ≤ q ^ 2 * r ^ 2 := by positivity
  have hJl : q ^ 2 * r ^ 2 ≤ q * r := by nlinarith
  have hlP : q * r ≤ (q ^ 2 + r ^ 2) / 2 := by nlinarith [sq_nonneg (q - r)]
  have hP2 : q ^ 2 + r ^ 2 ≤ (0.41:ℝ) := by nlinarith
  have hP1 : (0.05:ℝ) ≤ q ^ 2 + r ^ 2 := by nlinarith
  have hmub := m_mu (q * r) (q ^ 2 * r ^ 2) lm K T (r ^ 2) n (q ^ 2 + r ^ 2) hJ0 hJl hlP hP2
    hlmb.1 hlmb.2 hKT.1.1 hKT.1.2 hKT.2.1 hKT.2.2 hn hNn hNR hR2
  obtain ⟨mu', hmu_def⟩ : ∃ m : ℝ, m = q * r - lm * (q ^ 2 * r ^ 2)
      + ((1 - lm) * (K - T) + r ^ 2 - n) / 16 := ⟨_, rfl⟩
  rw [← hmu_def] at hmub
  have hlm_def : lm * (8 + K) = 4 + t ^ 2 + K + r ^ 2 - n := by
    rw [hlm_def']; field_simp [show (8 + K) ≠ 0 by linarith [hKT.1.1]]
  have hg0 : 0 ≤ (4 + t ^ 2) * (q ^ 2 + r ^ 2) + (q * r - q ^ 2 * r ^ 2) - n * r ^ 2 := by
    have h1 : (0.2:ℝ) ≤ (4 + t ^ 2) * (q ^ 2 + r ^ 2) := by nlinarith
    have h2 : q * r - q ^ 2 * r ^ 2 ≥ 0 := by linarith
    have h3 : n * r ^ 2 ≤ 0.01 := by nlinarith
    linarith
  intro k0 k1 k2 k3 k4
  simp only [E0_0, E0, E1_0, E1, E2_0, E2_1, E2_2, E2, E3_0, E3_1, E3_2, E3_3, E3_4, E3, E4_0, E4_1, E4_2, E4_3, E4_4, E4_5, E4_6, E4] at k0 k1 k2 k3 k4
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = dH * (4 + t ^ 2) + 2 * t * dt := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ x : ℝ, x = 16 * t ^ 2 * dH + 16 * t * dt := ⟨_, rfl⟩
  obtain ⟨dR, hdR⟩ : ∃ x : ℝ, x = dH * r ^ 2 + 2 * r * dr := ⟨_, rfl⟩
  obtain ⟨dN, hdN_def⟩ : ∃ x : ℝ, x = dH * n + dn := ⟨_, rfl⟩
  obtain ⟨dg, hdg_def⟩ : ∃ x : ℝ, x = δ * (q ^ 2 + r ^ 2)
      + (4 + t ^ 2) * ((dH * q ^ 2 + 2 * q * dq) + dR) + dH * (q * r - q ^ 2 * r ^ 2)
      + ((dH * q * r + dq * r + q * dr) - (dH * q ^ 2 * r ^ 2 + 2 * q * dq * r ^ 2
        + 2 * q ^ 2 * r * dr)) - dN * r ^ 2 - n * dR := ⟨_, rfl⟩
  obtain ⟨dI, hdI_def⟩ : ∃ x : ℝ, x = 8 * ((dH * q ^ 2 + 2 * q * dq) + dR)
      + (dH * q * r + dq * r + q * dr) - (dH * q ^ 2 * r ^ 2 + 2 * q * dq * r ^ 2
        + 2 * q ^ 2 * r * dr) := ⟨_, rfl⟩
  have hZ : (dH * q ^ 2 + 2 * q * dq) + dH / 16 = 0 := by linear_combination k0
  have hdN : dN = -5 * δ - dR := by
    rw [hdN_def, hδ, hdR]; linear_combination -k1 - k0
  have hID : (dH * q * r + dq * r + q * dr) - (dH * q ^ 2 * r ^ 2 + 2 * q * dq * r ^ 2
        + 2 * q ^ 2 * r * dr) = K * dR + T * (dH * q ^ 2 + 2 * q * dq) + q ^ 2 * r ^ 2 * dH := by
    rw [hK_def, hT_def, hdR]
    field_simp
    ring
  have hIgeo : dI = (8 + K) * dR + (q ^ 2 * r ^ 2 - (8 + T) / 16) * dH := by
    rw [hdI_def]; linear_combination hID + (8 + T) * hZ
  have hggeo : dg = ((q ^ 2 + r ^ 2) + 5 * r ^ 2) * δ + ((4 + t ^ 2) + K + r ^ 2 - n) * dR
      + (q * r - ((4 + t ^ 2) + T) / 16) * dH := by
    rw [hdg_def]; linear_combination hID + ((4 + t ^ 2) + T) * hZ - r ^ 2 * hdN
  have hdg : dg = -5 * ((4 + t ^ 2) - (q ^ 2 + r ^ 2) - n - 1 / 16) * δ - 5 * ω / 2 := by
    rw [hdg_def, hδ, hω, hdN_def, hdR]
    linear_combination -k2 - 5 * (4 + t ^ 2) * k1
  have hdI' : 8 * ((4 + t ^ 2) - 4) * dI = -(40 * (8 * ((4 + t ^ 2) - 4))
      - 32 * ((4 + t ^ 2) * (q ^ 2 + r ^ 2) + (q * r - q ^ 2 * r ^ 2) - n * r ^ 2)) * δ
      - (20 * ((4 + t ^ 2) - (q ^ 2 + r ^ 2) - n - 1 / 16)
        + (8 * (q ^ 2 + r ^ 2) + q * r - q ^ 2 * r ^ 2)) * ω := by
    rw [hdI_def, hδ, hω, hdR]
    linear_combination (-20 * (8 * t ^ 2)) * k1 - 8 * (k3 + 4 * (4 + t ^ 2) * k2
      + 10 * (4 + t ^ 2) ^ 2 * k1)
  have hrow2' : -(3 / 8) * (8 * ((4 + t ^ 2) - 4)) * (8 * (q ^ 2 + r ^ 2) + q * r - q ^ 2 * r ^ 2) * δ
      + (5 / 4 * (8 * ((4 + t ^ 2) - 4))
        - 3 * ((4 + t ^ 2) * (q ^ 2 + r ^ 2) + (q * r - q ^ 2 * r ^ 2) - n * r ^ 2) / 2) * ω
      = 0 := by
    rw [hδ, hω]
    linear_combination -(k4 + 3 * (4 + t ^ 2) * k3 + 6 * (4 + t ^ 2) ^ 2 * k2
      + 10 * (4 + t ^ 2) ^ 3 * k1) - (3 / 2) * (8 * t ^ 2) * (k2 + 5 * (4 + t ^ 2) * k1)
  have hdH : dH * (8 - (4 + t ^ 2)) = δ - ω / 8 := by rw [hδ, hω]; ring
  clear k0 k1 k2 k3 k4
  have core := tan_core (4 + t ^ 2) (q ^ 2 + r ^ 2) (r ^ 2) n (q * r) (q ^ 2 * r ^ 2) lm K T mu'
    ((4 + t ^ 2) * (q ^ 2 + r ^ 2) + (q * r - q ^ 2 * r ^ 2) - n * r ^ 2) δ ω dH dR dN dg dI
    ⟨hu1, hu2⟩ ⟨hP1, hP2⟩ ⟨hn, hNn⟩ ⟨hR1, hR2⟩ hJ0 hJl hlP hKT.1 hlmb.1 hlmb.2 hmub hlm_def rfl hg0
    hdH hdN hIgeo hggeo hmu_def hdg hdI' hrow2'
  obtain ⟨hδ0, hω0, hdH0, hdR0, hdN0⟩ := core
  have hdt : dt = 0 := by
    rw [hδ, hdH0] at hδ0
    have : 2 * t * dt = 0 := by linarith
    have h2t : 2 * t ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_left h2t
  have hdr : dr = 0 := by
    rw [hdR, hdH0] at hdR0
    have : 2 * r * dr = 0 := by linarith
    have h2r : 2 * r ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_left h2r
  have hdq : dq = 0 := by
    rw [hdH0] at hZ
    have : 2 * q * dq = 0 := by linarith
    have h2q : 2 * q ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_left h2q
  have hdn : dn = 0 := by
    rw [hdN_def, hdH0] at hdN0
    linarith
  exact ⟨hdH0, hdt, hdq, hdr, hdn⟩

end

end GHUX.Spectral.Peso
