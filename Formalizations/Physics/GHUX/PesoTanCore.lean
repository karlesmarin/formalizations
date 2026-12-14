/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoMargins
public import Formalizations.Physics.GHUX.PesoAlgebra

/-!
# Tangent version of the 2×2 system of `lem:peso` (GHU X, T8)

Case `e = 0` of `eq:peso-sistema` (`cotasactivas.tex`, lines 138-141): for a vector of the
kernel of the differential, with means equal to the values, differentials instead of
differences and no higher-order terms. Level of real atoms (`H = 1`, `v = 8(u-4)`):
the bounds on the atoms enter as hypotheses.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

theorem tan_det (u P R N l J lm K mu' g : ℝ)
    (hu : (4.16:ℝ) ≤ u ∧ u ≤ 5.44) (hP : (0.05:ℝ) ≤ P ∧ P ≤ 0.41)
    (hN : (0:ℝ) ≤ N ∧ N ≤ 0.0016) (hR : (0.04:ℝ) ≤ R ∧ R ≤ 0.25)
    (hJ0 : 0 ≤ J) (hJl : J ≤ l) (hlP : l ≤ P / 2)
    (hK : 0 < K ∧ K ≤ 1) (hlm : (0.52:ℝ) ≤ lm) (hlm' : lm < 0.744) (hmu : -0.076 < mu' ∧ mu' < 0.26)
    (hg_def : g = u * P + (l - J) - N * R) (hg0 : 0 ≤ g) :
    0.1 < ((5 * (1 - lm) * K + 4 * P + 5 / 16 - mu' / (8 - u)) - 32 * lm * (g / (8 * (u - 4))))
        * (5 / 4 - 3 * (g / (8 * (u - 4))) / 2)
      + (lm * (20 * (u - P - N - 1 / 16) + (8 * P + l - J)) / (8 * (u - 4)) - 5 / 2
        + mu' / (8 - u) / 8) * (3 * (8 * P + l - J) / 8) := by
  have hv0 : 0 < 8 * (u - 4) := by linarith [hu.1]
  have hD : (2.56:ℝ) ≤ 8 - u := by linarith [hu.2]
  have hρ : 0 ≤ g / (8 * (u - 4)) := div_nonneg hg0 hv0.le
  have hI0 : 0 ≤ 8 * P + l - J := by linarith
  have ha0 : 0 ≤ l - J := by linarith
  have hP0 : 0 < P := by linarith [hP.1]
  have hAb := m_A lm K P mu' (8 - u) hlm hlm' hK.1 hK.2 hP.2 hP0.le hmu.1 hmu.2 hD
  have hBI76 : (76.99:ℝ) ≤ 20 * (u - P - N - 1 / 16) + (8 * P + l - J) := by
    linarith [hu.1, hP.2, hN.2]
  have hv11 : 8 * (u - 4) ≤ 11.53 := by linarith [hu.2]
  have hY0 := m_Y lm (20 * (u - P - N - 1 / 16) + (8 * P + l - J)) (8 * (u - 4)) mu' (8 - u)
    hlm hBI76 hv0 hv11 hmu.1 hD
  have e8 : mu' / (8 * (8 - u)) = mu' / (8 - u) / 8 := by field_simp
  rw [e8] at hY0
  have hmuD : -0.01 ≤ mu' / (8 - u) / 8 := by
    rw [← e8, le_div_iff₀ (by linarith)]; linarith [hmu.1]
  have hY : lm * (20 * (u - P - N - 1 / 16) + (8 * P + l - J)) / (8 * (u - 4)) - 2.51 ≤
      lm * (20 * (u - P - N - 1 / 16) + (8 * P + l - J)) / (8 * (u - 4)) - 5 / 2
        + mu' / (8 - u) / 8 := by linarith
  have hI85 : 8 * P + l - J ≤ 8.5 * P := by linarith
  have hBI : 20 * u - 6.21 ≤ 20 * (u - P - N - 1 / 16) + (8 * P + l - J) := by
    linarith [hP.2, hN.2]
  have hNR : 0 ≤ N * R := mul_nonneg hN.1 (by linarith [hR.1])
  have hg' : g ≤ (u + 0.027) * P + 1.015 * (l - J) := by
    linarith [hNR, hP0, ha0, hg_def]
  have hmE := m_E u P (l - J) (u - P - N - 1 / 16) (8 * P + l - J) g 0 hu.1 hu.2 hP0 ha0
    (by linarith) (by ring) hBI hg' (by norm_num; linarith)
  have eρ : g / (8 * (u - 4)) * (8 * (u - 4)) = g := div_mul_cancel₀ _ hv0.ne'
  have hEb : (19.5 * u - 43) * P <
      0.35 * (8 * P + l - J) * (20 * (u - P - N - 1 / 16) + (8 * P + l - J))
        - 40 * (g / (8 * (u - 4)) * (8 * (u - 4))) - 100 * (0 * (8 * (u - 4))) := by
    rw [eρ]; linarith [hmE]
  have hlE := m_lE u lm P _ (8 * (u - 4)) hu.1 hu.2 hlm hP0 hEb hv0 (by linarith)
  exact m_det ((5 * (1 - lm) * K + 4 * P + 5 / 16 - mu' / (8 - u)) - 32 * lm * (g / (8 * (u - 4))))
    (lm * (20 * (u - P - N - 1 / 16) + (8 * P + l - J)) / (8 * (u - 4)) - 5 / 2
        + mu' / (8 - u) / 8)
    (3 * (8 * P + l - J) / 8) (5 / 4 - 3 * (g / (8 * (u - 4))) / 2)
    (5 * (1 - lm) * K + 4 * P + 5 / 16 - mu' / (8 - u)) lm (g / (8 * (u - 4))) 0
    (8 * P + l - J) (20 * (u - P - N - 1 / 16) + (8 * P + l - J)) (8 * (u - 4)) P
    (0.35 * (8 * P + l - J) * (20 * (u - P - N - 1 / 16) + (8 * P + l - J))
        - 40 * (g / (8 * (u - 4)) * (8 * (u - 4))) - 100 * (0 * (8 * (u - 4))))
    (by ring) (by ring) hAb.1 hAb.2 hlm hρ le_rfl (by norm_num) hv0 hY hY0.le
    (by linarith) hI0 hI85 hP.1 hP.2 rfl hlE

theorem tan_core (u P R N l J lm K T mu' g δ ω dH dR dN dg dI : ℝ)
    (hu : (4.16:ℝ) ≤ u ∧ u ≤ 5.44) (hP : (0.05:ℝ) ≤ P ∧ P ≤ 0.41)
    (hN : (0:ℝ) ≤ N ∧ N ≤ 0.0016) (hR : (0.04:ℝ) ≤ R ∧ R ≤ 0.25)
    (hJ0 : 0 ≤ J) (hJl : J ≤ l) (hlP : l ≤ P / 2)
    (hK : 0 < K ∧ K ≤ 1) (hlm : (0.52:ℝ) ≤ lm) (hlm' : lm < 0.744) (hmu : -0.076 < mu' ∧ mu' < 0.26)
    (hlm_def : lm * (8 + K) = u + K + R - N)
    (hg_def : g = u * P + (l - J) - N * R) (hg0 : 0 ≤ g)
    (hdH : dH * (8 - u) = δ - ω / 8) (hdN : dN = -5 * δ - dR)
    (hIgeo : dI = (8 + K) * dR + (J - (8 + T) / 16) * dH)
    (hggeo : dg = (P + 5 * R) * δ + (u + K + R - N) * dR + (l - (u + T) / 16) * dH)
    (hmu_def : mu' = l - lm * J + ((1 - lm) * (K - T) + R - N) / 16)
    (hdg : dg = -5 * (u - P - N - 1 / 16) * δ - 5 * ω / 2)
    (hdI' : 8 * (u - 4) * dI = -(40 * (8 * (u - 4)) - 32 * g) * δ
      - (20 * (u - P - N - 1 / 16) + (8 * P + l - J)) * ω)
    (hrow2' : -(3 / 8) * (8 * (u - 4)) * (8 * P + l - J) * δ
      + (5 / 4 * (8 * (u - 4)) - 3 * g / 2) * ω = 0) :
    δ = 0 ∧ ω = 0 ∧ dH = 0 ∧ dR = 0 ∧ dN = 0 := by
  have hv0 : 0 < 8 * (u - 4) := by linarith [hu.1]
  have hiv : 8 * (u - 4) * (8 * (u - 4))⁻¹ = 1 := mul_inv_cancel₀ hv0.ne'
  have hdI : dI = -(40 - 32 * (g / (8 * (u - 4)))) * δ
      - (20 * (u - P - N - 1 / 16) + (8 * P + l - J)) * ω / (8 * (u - 4)) := by
    simp only [div_eq_mul_inv]
    linear_combination (8 * (u - 4))⁻¹ * hdI' - (dI + 40 * δ) * hiv
  have hrow2 : -(3 * (8 * P + l - J) / 8) * δ + (5 / 4 - 3 * (g / (8 * (u - 4))) / 2) * ω = 0 := by
    simp only [div_eq_mul_inv]
    linear_combination (8 * (u - 4))⁻¹ * hrow2' - (-(3 / 8) * (8 * P + l - J) * δ + 5 / 4 * ω) * hiv
  have hvl : (1.28:ℝ) ≤ 8 * (u - 4) := by linarith [hu.1]
  have hD : (2.56:ℝ) ≤ 8 - u := by linarith [hu.2]
  have hD0 : 8 - u ≠ 0 := by linarith
  have hK8 : 8 + K ≠ 0 := by linarith [hK.1]
  -- first row (e = 0)
  have E := eliminacion dI dg dR dH δ u K T R N P l J hK8 hIgeo hggeo
  have hmu_a : mu' = mu l J lm K T R N := by simp only [mu]; exact hmu_def
  have hlam : lm = lam u K R N := by
    unfold lam; field_simp; linarith [hlm_def]
  have hdH' : dH = (δ - ω / 8) / (8 - u) := by
    rw [eq_div_iff hD0]; exact hdH
  have h1 : (5 * (1 - lm) * K + 4 * P + 5 / 16 - mu' / (8 - u) - 32 * lm * (g / (8 * (u - 4)))) * δ
      + (lm * (20 * (u - P - N - 1 / 16) + (8 * P + l - J)) / (8 * (u - 4)) - 5 / 2
        + mu' / (8 - u) / 8) * ω = 0 := by
    have E' : dg - lm * dI = (P + 5 * R) * δ + mu' * dH := by rw [hmu_a, hlam]; exact E
    rw [hdg, hdI, hdH'] at E'
    linear_combination E' - 5 * δ * hlm_def
  have hdet := tan_det u P R N l J lm K mu' g hu hP hN hR hJ0 hJl hlP hK hlm hlm' hmu hg_def hg0
  obtain ⟨hδ0, hω0⟩ := sistema_nulo _ _ _ _ δ ω (ne_of_gt (lt_trans (by norm_num) hdet)) h1 hrow2
  have hdH0 : dH = 0 := by
    rw [hδ0, hω0] at hdH
    have : dH * (8 - u) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hD0
  have hI0' : dI = 0 := by rw [hdI, hδ0, hω0]; simp
  have hdR : dR = 0 := by
    rw [hI0', hdH0] at hIgeo
    have : (8 + K) * dR = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hK8
  exact ⟨hδ0, hω0, hdH0, hdR, by rw [hdN, hδ0, hdR]; ring⟩

end GHUX.Spectral.Peso
