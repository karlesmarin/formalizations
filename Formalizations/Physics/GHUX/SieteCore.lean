/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteMVT

/-!
# Real core of `th:siete` (GHU X, T9)

The comparison of two solutions of `app:siete` as a theorem over real numbers: if two candidates,
with mean of `H` equal to one, share the normalized data `(S, N, Z_a, L, T, Y, p₉)` and satisfy the
margins of the box, then `Δb = 0` and all the differences vanish.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

set_option linter.unusedVariables false

namespace GHUX.Siete
noncomputable section

/-- Positive denominator of `γ`, with the same hypotheses as `gamma_bounds`. -/
theorem gamma_den {Q u R l S V : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) (hV0 : 0 ≤ V)
    (hV : V ≤ 3 / 1000000000) (hVS : 4 * V ≤ S ^ 2) (hu2 : u ≤ 136 / 25)
    (hR0 : 0 ≤ R) (hR : R ≤ 1 / 4) (hρ0 : 0 < rho Q u R l) :
    0 < 40 * (8 - u) - 8 * V + (Cc S V - 8 * R / 5) * rho Q u R l := by
  obtain ⟨hC1, hC2⟩ := C_bounds hS0 hS hV0 hVS
  have hCR0 : 0 ≤ Cc S V - 8 * R / 5 := by linarith
  have hr0 : 0 ≤ (Cc S V - 8 * R / 5) * rho Q u R l := mul_nonneg hCR0 hρ0.le
  nlinarith

/-- Quantities of a candidate as functions of `(H, t, q, r, b)`. -/
def uC (H t : ℝ) : ℝ := H * (4 + t ^ 2)
def JC (H t : ℝ) : ℝ := H ^ 2 * t ^ 2
def QC (H q : ℝ) : ℝ := H * q ^ 2
def RC (H r : ℝ) : ℝ := H * r ^ 2
def lC (H q r : ℝ) : ℝ := H * q * r
def VC (S b : ℝ) : ℝ := (S - b) * b

/-- Range facts of a candidate (box `eq:caja`, `.84 < H < 1.16`). -/
theorem cand_facts {S H t q r b : ℝ} (hH0 : (0.84 : ℝ) < H) (hH1 : H < 1.16)
    (ht0 : (0.4 : ℝ) ≤ t) (ht1 : t ≤ 1.2) (hq0 : (0.1 : ℝ) ≤ q) (hq1 : q ≤ 0.4)
    (hr0 : (0.2 : ℝ) ≤ r) (hr1 : r ≤ 0.5) (hb0 : 0 ≤ b) (hb1 : b ≤ S) :
    0 < QC H q ∧ QC H q ≤ 4 / 25 * H ∧ 0 ≤ RC H r ∧ RC H r ≤ H / 4 ∧ 0 < lC H q r ∧
      lC H q r ≤ H / 5 ∧ lC H q r ≤ 5 * QC H q ∧ RC H r ≤ 5 * lC H q r ∧
      104 / 25 * H ≤ uC H t ∧ uC H t ≤ 136 / 25 * H ∧ 0 ≤ JC H t ∧ JC H t ≤ 2 ∧
      uC H t ≤ 32 / 5 ∧ 0 ≤ uC H t ∧ 0 ≤ VC S b ∧ 4 * VC S b ≤ S ^ 2 := by
  have hHp : 0 < H := by linarith
  have ht2 : (0.16 : ℝ) ≤ t ^ 2 := by nlinarith
  have ht3 : t ^ 2 ≤ 1.44 := by nlinarith
  have hq2 : (0.01 : ℝ) ≤ q ^ 2 := by nlinarith
  have hq3 : q ^ 2 ≤ 0.16 := by nlinarith
  have hr2 : (0.04 : ℝ) ≤ r ^ 2 := by nlinarith
  have hr3 : r ^ 2 ≤ 0.25 := by nlinarith
  have hqr : 0 < q * r := by positivity
  have hqr2 : q * r ≤ 0.2 := by nlinarith
  have hqr3 : q * r ≤ 5 * q ^ 2 := by nlinarith
  have hqr4 : r ^ 2 ≤ 5 * (q * r) := by nlinarith
  simp only [QC, RC, lC, uC, JC, VC]
  refine ⟨by positivity, by nlinarith, by positivity, by nlinarith, by positivity, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith, by positivity, ?_, ?_, by positivity,
    by nlinarith, by nlinarith [sq_nonneg (S - 2 * b)]⟩
  · have : H ^ 2 ≤ 1.16 ^ 2 := by gcongr
    nlinarith
  · nlinarith

/-- `E = J²Q/H = J² q²`. -/
theorem E_eq_q {H t q : ℝ} (hH : H ≠ 0) :
    Eterm (JC H t) (QC H q) H = (JC H t) ^ 2 * q ^ 2 := by
  simp only [Eterm, JC, QC]; field_simp

set_option maxHeartbeats 2000000 in
/-- **Core of `app:siete`.** Two candidates `(H_i, t_i, q_i, r_i, b_i)` of the box, with mean of
`H` equal to one, `.84 < H_i < 1.16` and common `S`, that share `Z_a`, `T`, `L`, `Y` and `p₉/9`
(eq:nueve), are equal in `(H, t, q, r, b)`. -/
theorem core {S H1 H2 t1 t2 q1 q2 r1 r2 b1 b2 : ℝ}
    (hS0 : 0 ≤ S) (hS : S ≤ 21 / 100000) (hmean : H1 + H2 = 2)
    (hH1a : (0.84 : ℝ) < H1) (hH1b : H1 < 1.16) (hH2a : (0.84 : ℝ) < H2) (hH2b : H2 < 1.16)
    (ht1a : (0.4 : ℝ) ≤ t1) (ht1b : t1 ≤ 1.2) (hq1a : (0.1 : ℝ) ≤ q1) (hq1b : q1 ≤ 0.4)
    (hr1a : (0.2 : ℝ) ≤ r1) (hr1b : r1 ≤ 0.5) (hb1a : 0 ≤ b1) (hb1b : b1 ≤ S)
    (ht2a : (0.4 : ℝ) ≤ t2) (ht2b : t2 ≤ 1.2) (hq2a : (0.1 : ℝ) ≤ q2) (hq2b : q2 ≤ 0.4)
    (hr2a : (0.2 : ℝ) ≤ r2) (hr2b : r2 ≤ 0.5) (hb2a : 0 ≤ b2) (hb2b : b2 ≤ S)
    (hV1 : VC S b1 ≤ 3 / 1000000000) (hV2 : VC S b2 ≤ 3 / 1000000000)
    (hZ : QC H1 q1 + H1 / 16 = QC H2 q2 + H2 / 16)
    (hT : 5 * uC H1 t1 + RC H1 r1 - VC S b1 = 5 * uC H2 t2 + RC H2 r2 - VC S b2)
    (hL : H1 * RC H1 r1 / 16 + uC H1 t1 * QC H1 q1 + H1 * lC H1 q1 r1 =
      H2 * RC H2 r2 / 16 + uC H2 t2 * QC H2 q2 + H2 * lC H2 q2 r2)
    (hY : Yf (uC H1 t1) (RC H1 r1) (JC H1 t1) H1 (VC S b1) S =
      Yf (uC H2 t2) (RC H2 r2) (JC H2 t2) H2 (VC S b2) S)
    (hN : S * W (uC H1 t1) (JC H1 t1) H1 (VC S b1) S + 4 * b1 * Eterm (JC H1 t1) (QC H1 q1) H1 =
      S * W (uC H2 t2) (JC H2 t2) H2 (VC S b2) S + 4 * b2 * Eterm (JC H2 t2) (QC H2 q2) H2) :
    b1 = b2 ∧ H1 = H2 ∧ t1 = t2 ∧ q1 = q2 ∧ r1 = r2 := by
  have gq1 : q1 ^ 2 ≤ 4 / 25 := by
    calc q1 ^ 2 ≤ (0.4 : ℝ) ^ 2 := by gcongr
      _ = 4 / 25 := by norm_num
  have gq2 : q2 ^ 2 ≤ 4 / 25 := by
    calc q2 ^ 2 ≤ (0.4 : ℝ) ^ 2 := by gcongr
      _ = 4 / 25 := by norm_num
  obtain ⟨fQ1, fQ1', fR1, fR1', fl1, fl1', fl1'', fR1'', fu1, fu1b, fJ1, fJ1', fu1b2, fu1c, fV1,
    fV1'⟩ := cand_facts (S := S) hH1a hH1b ht1a ht1b hq1a hq1b hr1a hr1b hb1a hb1b
  obtain ⟨fQ2, fQ2', fR2, fR2', fl2, fl2', fl2'', fR2'', fu2, fu2b, fJ2, fJ2', fu2b2, fu2c, fV2,
    fV2'⟩ := cand_facts (S := S) hH2a hH2b ht2a ht2b hq2a hq2b hr2a hr2b hb2a hb2b
  -- notation
  set Q1 := QC H1 q1; set Q2 := QC H2 q2; set R1 := RC H1 r1; set R2 := RC H2 r2
  set l1 := lC H1 q1 r1; set l2 := lC H2 q2 r2; set u1 := uC H1 t1; set u2 := uC H2 t2
  set J1 := JC H1 t1; set J2 := JC H2 t2; set V1 := VC S b1; set V2 := VC S b2
  have hH : mn H1 H2 = 1 := by simp only [mn]; linarith
  have hJd1 : J1 = H1 * u1 - 4 * H1 ^ 2 := by simp only [J1, u1, JC, uC]; ring
  have hJd2 : J2 = H2 * u2 - 4 * H2 ^ 2 := by simp only [J2, u2, JC, uC]; ring
  have hl1 : l1 ^ 2 = Q1 * R1 := by simp only [l1, Q1, R1, lC, QC, RC]; ring
  have hl2 : l2 ^ 2 = Q2 * R2 := by simp only [l2, Q2, R2, lC, QC, RC]; ring
  have hlm : mn l1 l2 ≠ 0 := by simp only [mn]; positivity
  -- medias
  have mQ0 : 0 < mn Q1 Q2 := by simp only [mn]; positivity
  have mQ1 : mn Q1 Q2 ≤ 4 / 25 := by simp only [mn]; linarith
  have mR0 : 0 ≤ mn R1 R2 := by simp only [mn]; positivity
  have mR1 : mn R1 R2 ≤ 1 / 4 := by simp only [mn]; linarith
  have ml0 : 0 < mn l1 l2 := by simp only [mn]; positivity
  have ml1 : mn l1 l2 ≤ 1 / 5 := by simp only [mn]; linarith
  have ml2 : mn l1 l2 / 5 ≤ mn Q1 Q2 := by simp only [mn]; linarith
  have ml3 : mn R1 R2 ≤ 5 * mn l1 l2 := by simp only [mn]; linarith
  have mu0 : 104 / 25 ≤ mn u1 u2 := by simp only [mn]; linarith
  have mu1 : mn u1 u2 ≤ 136 / 25 := by simp only [mn]; linarith
  have mV0 : 0 ≤ mn V1 V2 := by simp only [mn]; positivity
  have mV1 : mn V1 V2 ≤ 3 / 1000000000 := by simp only [mn]; linarith
  have mV2 : 4 * mn V1 V2 ≤ S ^ 2 := by simp only [mn]; linarith
  -- ΔL = 0 and ΔR
  have hdL := deltaL hH hl1 hl2 hlm hZ hT
  have hLz : A1 (mn Q1 Q2) (mn l1 l2) * dl R1 R2 + mn Q1 Q2 * dl V1 V2 / 5 -
      B1 (mn u1 u2) (mn R1 R2) (mn l1 l2) * dl H1 H2 = 0 := by
    rw [← hdL]; linarith
  have hA := A1_gt ml0 ml2 mQ1
  have hAne : A1 (mn Q1 Q2) (mn l1 l2) ≠ 0 := by intro h; rw [h] at hA; norm_num at hA
  have hB0 := B1_pos mu0 mR0 mR1 ml0 ml1
  have hB1 := B1_lt mu1 mR0 ml0 ml3
  obtain ⟨hρ0, hρ1⟩ := rho_bounds hA hB0 hB1
  obtain ⟨hκ0, hκ1⟩ := kappa_bounds mQ0 mQ1 hA
  have eR := elim_R hAne hLz
  have hY2 := deltaY (S := S) hH hJd1 hJd2 hT
  have hrow : (Cc S (mn V1 V2) + Dd (mn u1 u2) (mn R1 R2) S (mn V1 V2)) * dl V1 V2 -
      (Cc S (mn V1 V2) - 8 * mn R1 R2 / 5) * dl R1 R2 -
      (40 * (8 - mn u1 u2) - 8 * mn V1 V2) * dl H1 H2 = 0 := by
    rw [← hY2]; linarith
  have hden := gamma_den (Q := mn Q1 Q2) (l := mn l1 l2) hS0 hS mV0 mV1 mV2 mu1 mR0 mR1 hρ0
  have eH := elim_H hden.ne' eR hrow
  obtain ⟨hγ0, hγ1⟩ := gamma_bounds hS0 hS mV0 mV1 mV2 mu0 mu1 mR0 mR1 hρ0 hρ1 hκ0 hκ1
  have eU := deltaU hT
  have eJ := deltaJ hH hJd1 hJd2
  obtain ⟨bR, bu, bJ, bH⟩ := delta_bounds eH eR eU eJ hγ0 hγ1 hρ0 hρ1 hκ0 hκ1 mu0 mu1
  -- mean value of W
  obtain ⟨wu, wJ, wH, wV, w1, w2, w3, w4, hm⟩ := W_mvt (S := S) (u1 := u1) (u2 := u2)
    (J1 := J1) (J2 := J2) (H1 := H1) (H2 := H2) (V1 := V1) (V2 := V2)
    fu1c fu1b2 fu2c fu2b2 fJ1 fJ1' fJ2 fJ2' (by linarith) (by linarith) (by linarith)
    (by linarith) fV1 hV1 fV2 hV2 hS0 hS
  have hdW := deltaW_bound (dW := W u2 J2 H2 V2 S - W u1 J1 H1 V1 S)
    (du := dl u1 u2) (dJ := dl J1 J2) (dH := dl H1 H2) (dV := dl V1 V2)
    (by rw [hm]; simp only [dl]) w1 w2 w3 w4 bu bJ bH
  -- E
  have hH1ne : H1 ≠ 0 := by intro h; rw [h] at hH1a; norm_num at hH1a
  have hH2ne : H2 ≠ 0 := by intro h; rw [h] at hH2a; norm_num at hH2a
  have hE1 : Eterm J1 Q1 H1 = J1 ^ 2 * q1 ^ 2 := E_eq_q hH1ne
  have hE2 : Eterm J2 Q2 H2 = J2 ^ 2 * q2 ^ 2 := E_eq_q hH2ne
  have hZa0 : 0 ≤ Q1 + H1 / 16 := by linarith
  have hZa1 : Q1 + H1 / 16 ≤ 0.2225 := by simp only [mn] at mQ1 hH; linarith
  have hg := delta_g (Za := Q1 + H1 / 16) (H1 := H1) (H2 := H2) hmean hH1a hH1b hZa0 hZa1
  have hg1 : (Q1 + H1 / 16) / H1 - 1 / 16 = q1 ^ 2 := by simp only [Q1, QC]; field_simp; ring
  have hg2 : (Q1 + H1 / 16) / H2 - 1 / 16 = q2 ^ 2 := by
    rw [hZ]; simp only [Q2, QC]; field_simp; ring
  rw [hg1, hg2] at hg
  have hdg : |q2 ^ 2 - q1 ^ 2| ≤ 0.2225 / 0.84 * (1 / 10 * |dl V1 V2|) := by
    refine hg.trans ?_
    have : |H2 - H1| ≤ 1 / 10 * |dl V1 V2| := bH
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hdE := delta_E (J1 := J1) (J2 := J2) (g1 := q1 ^ 2) (g2 := q2 ^ 2) (dV := dl V1 V2)
    fJ1 fJ1' fJ2 fJ2' (sq_nonneg q1) gq1 (sq_nonneg q2) gq2 bJ hdg
  have lo1 := E_lower (H := H1) (t := t1) (q := q1) hH1a.le ht1a hq1a
  have lo2 := E_lower (H := H2) (t := t2) (q := q2) hH2a.le ht2a hq2a
  have hEm : (0.0005 : ℝ) < 4 * ((J1 ^ 2 * q1 ^ 2 + J2 ^ 2 * q2 ^ 2) / 2) := by
    simp only [J1, J2, JC]; linarith
  have hdV : dl V1 V2 = (S - b2) * b2 - (S - b1) * b1 := rfl
  have hsep := separation hS0 hS hb1a hb1b hb2a hb2b hEm
    (dW := W u2 J2 H2 V2 S - W u1 J1 H1 V1 S) (by rw [← hdV]; exact hdW) (by rw [← hdV]; exact hdE)
    (by rw [hE1, hE2] at hN; linarith)
  have hV12 : dl V1 V2 = 0 := by rw [hdV, hsep]; ring
  have hdH : dl H1 H2 = 0 := by rw [eH, hV12, mul_zero]
  have hdR : dl R1 R2 = 0 := by rw [eR, hdH, hV12]; ring
  have hdu : dl u1 u2 = 0 := by rw [eU, hV12, hdR]; ring
  simp only [dl] at hdH hdR hdu
  have hHeq : H1 = H2 := by linarith
  subst hHeq
  have hHp : 0 < H1 := by linarith
  refine ⟨hsep, rfl, ?_, ?_, ?_⟩
  · have : H1 * t1 ^ 2 = H1 * t2 ^ 2 := by
      have hdu' : H1 * (4 + t2 ^ 2) - H1 * (4 + t1 ^ 2) = 0 := hdu
      linear_combination -hdu'
    have := mul_left_cancel₀ hHp.ne' this
    exact (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).mp this
  · have : H1 * q1 ^ 2 = H1 * q2 ^ 2 := by
      have hZ' : H1 * q1 ^ 2 + H1 / 16 = H1 * q2 ^ 2 + H1 / 16 := hZ
      linear_combination hZ'
    have := mul_left_cancel₀ hHp.ne' this
    exact (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).mp this
  · have : H1 * r1 ^ 2 = H1 * r2 ^ 2 := by
      have hdR' : H1 * r2 ^ 2 - H1 * r1 ^ 2 = 0 := hdR
      linear_combination -hdR'
    have := mul_left_cancel₀ hHp.ne' this
    exact (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).mp this

end
end GHUX.Siete
