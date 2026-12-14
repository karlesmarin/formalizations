/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteCore

/-!
# Infinitesimal core of `th:siete` (GHU X, T9, gap H4(c))

The same computation as `SieteCore.core` with differentials instead of differences and pointwise
values instead of means, at the point with `H = 1` (the unit of mass is chosen for this). It is
pure real algebra: the hypotheses `h1..h8` are the relations between differentials that come from
differentiating along a curve, with the seven data having zero derivative.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

set_option linter.unusedVariables false

namespace GHUX.Siete
noncomputable section

/-- Bound of `dE`: `|2 J q² dJ − J² Z_a dH| ≤ |dV|`. -/
theorem inf_dE {J q2 Za dJ dH dV : ℝ} (hJ0 : 0 ≤ J) (hJ : J ≤ 2) (hq0 : 0 ≤ q2)
    (hq : q2 ≤ 4 / 25) (hZ0 : 0 ≤ Za) (hZ : Za ≤ 0.2225) (hdJ : |dJ| ≤ 2 / 5 * |dV|)
    (hdH : |dH| ≤ 1 / 10 * |dV|) : |2 * J * q2 * dJ - J ^ 2 * Za * dH| ≤ |dV| := by
  have a1 : |2 * J * q2| ≤ 2 * 2 * (4 / 25) := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have a2 : |J ^ 2 * Za| ≤ 4 * 0.2225 := by
    rw [abs_of_nonneg (by positivity)]
    have : J ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have h0 := abs_nonneg dV
  have t1 : |2 * J * q2 * dJ| ≤ (2 * 2 * (4 / 25)) * (2 / 5 * |dV|) := by
    rw [abs_mul]; exact mul_le_mul a1 hdJ (abs_nonneg _) (by norm_num)
  have t2 : |J ^ 2 * Za * dH| ≤ (4 * 0.2225) * (1 / 10 * |dV|) := by
    rw [abs_mul]; exact mul_le_mul a2 hdH (abs_nonneg _) (by norm_num)
  have := abs_sub (2 * J * q2 * dJ) (J ^ 2 * Za * dH)
  have e : (2 * 2 * (4 / 25)) * (2 / 5 * |dV|) + (4 * 0.2225) * (1 / 10 * |dV|) ≤ |dV| := by
    linarith
  linarith

/-- Infinitesimal separation: `S dW + 4 E db + 4 b dE = 0` forces `db = 0`. -/
theorem inf_separation {S b E db dW dE dV : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000)
    (hb0 : 0 ≤ b) (hb : b ≤ S) (hE : (0.0005 : ℝ) < 4 * E)
    (hdV : dV = (S - 2 * b) * db) (hdW : |dW| ≤ 7000 * |dV|) (hdE : |dE| ≤ |dV|)
    (h : S * dW + 4 * E * db + 4 * b * dE = 0) : db = 0 := by
  have hV : |dV| ≤ S * |db| := by
    rw [hdV, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith
  have h1 : 4 * E * |db| ≤ S * |dW| + 4 * b * |dE| := by
    have : 4 * E * db = -(S * dW) - 4 * b * dE := by linarith
    have h2 : |4 * E * db| ≤ S * |dW| + 4 * b * |dE| := by
      rw [this]
      calc _ ≤ |S * dW| + |4 * b * dE| := by
            refine (abs_sub _ _).trans ?_; rw [abs_neg]
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hS0, abs_of_nonneg (by positivity :
              (0 : ℝ) ≤ 4 * b)]
    rwa [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * E)] at h2
  by_contra hne
  have hpos : 0 < |db| := abs_pos.mpr hne
  have h3 : S * |dW| ≤ S * (7000 * (S * |db|)) :=
    mul_le_mul_of_nonneg_left (hdW.trans (by gcongr)) hS0
  have h4 : 4 * b * |dE| ≤ 4 * S * (S * |db|) := by
    have : 4 * b ≤ 4 * S := by linarith
    calc 4 * b * |dE| ≤ 4 * S * |dE| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ ≤ 4 * S * (S * |db|) := by gcongr; exact hdE.trans hV
  have hS2 := upper_small hS0 hS
  have h5 : 4 * E * |db| ≤ 7004 * S ^ 2 * |db| := by nlinarith
  have h6 : (0.0005 : ℝ) * |db| < 4 * E * |db| := mul_lt_mul_of_pos_right hE hpos
  have h7 : 7004 * S ^ 2 * |db| < 0.0005 * |db| :=
    mul_lt_mul_of_pos_right (by linarith) hpos
  linarith

/-- Range facts of the point `H = 1`. -/
theorem inf_facts {S t q r b : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) (hb0 : 0 ≤ b) (hb : b ≤ S)
    (ht0 : (0.4 : ℝ) ≤ t) (ht1 : t ≤ 1.2) (hq0 : (0.1 : ℝ) ≤ q) (hq1 : q ≤ 0.4)
    (hr0 : (0.2 : ℝ) ≤ r) (hr1 : r ≤ 0.5) :
    (0.16 : ℝ) ≤ t ^ 2 ∧ t ^ 2 ≤ 1.44 ∧ (0.01 : ℝ) ≤ q ^ 2 ∧ q ^ 2 ≤ 0.16 ∧
      (0.04 : ℝ) ≤ r ^ 2 ∧ r ^ 2 ≤ 0.25 ∧ 0 < q * r ∧ q * r ≤ 0.2 ∧ q * r ≤ 5 * q ^ 2 ∧
      r ^ 2 ≤ 5 * (q * r) ∧ 0 ≤ (S - b) * b ∧ 4 * ((S - b) * b) ≤ S ^ 2 ∧
      104 / 25 ≤ 4 + t ^ 2 ∧ 4 + t ^ 2 ≤ 136 / 25 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by positivity, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith [sq_nonneg (S - 2 * b)], by nlinarith, by nlinarith⟩

set_option maxHeartbeats 1600000 in
/-- **Infinitesimal core** at the point `H = 1` (`u = 4+t²`, `J = t²`, `Q = q²`, `R = r²`,
`ℓ = q r`, `V = (S−b)b`): the eight relations between differentials force
`db = dH = du = dR = dQ = 0`. -/
theorem core_inf {S t q r b dH du dJ dQ dR dl dV db : ℝ}
    (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) (hb0 : 0 ≤ b) (hb : b ≤ S)
    (ht0 : (0.4 : ℝ) ≤ t) (ht1 : t ≤ 1.2) (hq0 : (0.1 : ℝ) ≤ q) (hq1 : q ≤ 0.4)
    (hr0 : (0.2 : ℝ) ≤ r) (hr1 : r ≤ 0.5) (hV : (S - b) * b ≤ 3 / 1000000000)
    (h1 : dQ = -dH / 16) (h2 : 5 * du + dR - dV = 0)
    (h3 : dJ = du - (8 - (4 + t ^ 2)) * dH) (h4 : 2 * (q * r) * dl = q ^ 2 * dR + r ^ 2 * dQ)
    (h5 : dR / 16 + r ^ 2 * dH / 16 + q ^ 2 * du + (4 + t ^ 2) * dQ + q * r * dH + dl = 0)
    (h6 : 2 * (5 * (4 + t ^ 2) + r ^ 2) / 5 * (5 * du + dR) + 8 * r ^ 2 * dR / 5 + 40 * dJ +
      2 * S ^ 2 * du + (8 * dH - 4 * du) * ((S - b) * b) +
      (8 - 4 * (4 + t ^ 2) - 2 * S ^ 2) * dV + 2 * ((S - b) * b) * dV = 0)
    (h7 : S * (Wu (4 + t ^ 2) (t ^ 2) 1 ((S - b) * b) S * du +
        WJ (4 + t ^ 2) (t ^ 2) 1 ((S - b) * b) S * dJ +
        WH (4 + t ^ 2) (t ^ 2) 1 ((S - b) * b) S * dH +
        WV (4 + t ^ 2) (t ^ 2) 1 ((S - b) * b) S * dV) +
      4 * ((t ^ 2) ^ 2 * q ^ 2) * db +
      4 * b * (2 * t ^ 2 * q ^ 2 * dJ - (t ^ 2) ^ 2 * (q ^ 2 + 1 / 16) * dH) = 0)
    (h8 : dV = (S - 2 * b) * db) :
    db = 0 ∧ dH = 0 ∧ du = 0 ∧ dR = 0 ∧ dQ = 0 := by
  set u := 4 + t ^ 2 with hu
  set Q := q ^ 2 with hQ
  set R := r ^ 2 with hR
  set l := q * r with hl
  set V := (S - b) * b with hVdef
  obtain ⟨t2a, t2b, q2a, q2b, r2a, r2b, hqr, hqr2, hqr3, hqr4, hV0, hV4, hu0, hu1⟩ :=
    inf_facts hS0 hS hb0 hb ht0 ht1 hq0 hq1 hr0 hr1
  have hl2 : l ^ 2 = Q * R := by simp only [hl, hQ, hR]; ring
  -- A₁ dR + Q dV/5 − B₁ dH = 0
  have hdl : dl = (Q * dR + R * dQ) / (2 * l) := by
    rw [eq_div_iff (by positivity)]; linarith
  have hdu : du = (dV - dR) / 5 := by linarith
  have hL : A1 Q l * dR + Q * dV / 5 - B1 u R l * dH = 0 := by
    have e : dl = (Q * dR + R * (-dH / 16)) / (2 * l) := by rw [← h1]; exact hdl
    rw [e, hdu, h1] at h5
    unfold A1 B1
    linear_combination h5
  have hA := A1_gt (Q := Q) (l := l) hqr (by linarith) (by linarith)
  have hAne : A1 Q l ≠ 0 := by intro h; rw [h] at hA; norm_num at hA
  have hB0 := B1_pos (u := u) (R := R) (l := l) hu0 (by linarith) (by linarith) hqr (by linarith)
  have hB1 := B1_lt (u := u) (R := R) (l := l) hu1 (by linarith) hqr hqr4
  obtain ⟨hρ0, hρ1⟩ := rho_bounds hA hB0 hB1
  obtain ⟨hκ0, hκ1⟩ := kappa_bounds (Q := Q) (l := l) (by linarith) (by linarith) hA
  have eR := elim_R hAne hL
  have hrow : (Cc S V + Dd u R S V) * dV - (Cc S V - 8 * R / 5) * dR -
      (40 * (8 - u) - 8 * V) * dH = 0 := by
    have h6' := h6
    rw [h3, hdu] at h6'
    unfold Cc Dd
    linear_combination h6'
  have hV3 : V ≤ 3 / 1000000000 := hV
  have hden := gamma_den (Q := Q) (l := l) hS0 hS hV0 hV3 hV4 hu1 (by linarith) (by linarith) hρ0
  have eH := elim_H hden.ne' eR hrow
  obtain ⟨hγ0, hγ1⟩ := gamma_bounds (Q := Q) (l := l) hS0 hS hV0 hV3 hV4 hu0 hu1
    (by linarith) (by linarith) hρ0 hρ1 hκ0 hκ1
  obtain ⟨bR, bu, bJ, bH⟩ := delta_bounds eH eR hdu h3 hγ0 hγ1 hρ0 hρ1 hκ0 hκ1 hu0 hu1
  have w1 := Wu_abs (4 + t ^ 2) (t ^ 2) 1 V S (by linarith) (by linarith) (by linarith)
    (by linarith) (by norm_num) (by norm_num) hV0 hV3 hS0 hS
  have w2 := WJ_abs (4 + t ^ 2) (t ^ 2) 1 V S (by linarith) (by linarith) (by linarith)
    (by linarith) (by norm_num) (by norm_num) hV0 hV3 hS0 hS
  have w3 := WH_abs (4 + t ^ 2) (t ^ 2) 1 V S (by linarith) (by linarith) (by linarith)
    (by linarith) (by norm_num) (by norm_num) hV0 hV3 hS0 hS
  have w4 := WV_abs (4 + t ^ 2) (t ^ 2) 1 V S (by linarith) (by linarith) (by linarith)
    (by linarith) (by norm_num) (by norm_num) hV0 hV3 hS0 hS
  have hdW := deltaW_bound (dW := Wu u (t ^ 2) 1 V S * du + WJ u (t ^ 2) 1 V S * dJ +
      WH u (t ^ 2) 1 V S * dH + WV u (t ^ 2) 1 V S * dV) rfl w1 w2 w3 w4 bu bJ bH
  have hdE := inf_dE (J := t ^ 2) (q2 := Q) (Za := Q + 1 / 16) (dJ := dJ) (dH := dH) (dV := dV)
    (by positivity) (by linarith) (by positivity) (by linarith) (by positivity) (by linarith)
    bJ bH
  have lo := E_lower (H := 1) (t := t) (q := q) (by norm_num) ht0 hq0
  simp only [one_pow, one_mul] at lo
  have hdb := inf_separation (S := S) (b := b) (E := (t ^ 2) ^ 2 * Q) (db := db)
    (dW := Wu u (t ^ 2) 1 V S * du + WJ u (t ^ 2) 1 V S * dJ +
      WH u (t ^ 2) 1 V S * dH + WV u (t ^ 2) 1 V S * dV)
    (dE := 2 * t ^ 2 * Q * dJ - (t ^ 2) ^ 2 * (Q + 1 / 16) * dH) (dV := dV) hS0 hS hb0 hb lo h8
    hdW hdE h7
  have hV0' : dV = 0 := by rw [h8, hdb]; ring
  have hH0 : dH = 0 := by rw [eH, hV0']; ring
  have hR0 : dR = 0 := by rw [eR, hH0, hV0']; ring
  have hu0' : du = 0 := by rw [hdu, hV0', hR0]; ring
  exact ⟨hdb, hH0, hu0', hR0, by rw [h1, hH0]; ring⟩

end
end GHUX.Siete
