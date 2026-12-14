/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteCore
public import Formalizations.Physics.GHUX.SieteMoments

/-!
# Assembly of `siete_injective` (GHU X, T9)

The seven data fix the normalized data `(S, N, Z_a, L, T, Y, p₉)` (bridge of traces and
moments), and the real core (`SieteCore.core`) with the change of unit `H̄ = 1` gives the equality
of the seven parameters.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

set_option linter.unusedVariables false

namespace GHUX.Spectral
namespace Parameters
open GHUX.Siete
noncomputable section

theorem trace_S (p : Parameters) : p.traceSum 1 = p.Sn := by
  rw [traceSum_P p 1 (by simpa using tr1 p)]
  simp only [P1, cc, raw, center, s, Sn]; ring

/-- `T = (p₂ − S²)/2 − A = 5u + R − V` in the normalized quantities. -/
theorem trace_T' (p : Parameters) :
    (p.traceSum 2 - p.Sn ^ 2) / 2 - p.An = 5 * p.un + p.Rn - p.Vn := by
  have := trace_T p
  simp only [An, Nn, Zn, Qn, Hn, Sn, un, Rn, Vn]
  linarith

/-- Normalized equalities from the seven data. -/
theorem normalized_eqs {p q : Parameters} (hp : BoxPos p) (hq : BoxPos q)
    (h : p.sevenData = q.sevenData) :
    p.Sn = q.Sn ∧ p.Nn = q.Nn ∧ p.An = q.An ∧ p.Ln = q.Ln ∧
      5 * p.un + p.Rn - p.Vn = 5 * q.un + q.Rn - q.Vn ∧
      Yf p.un p.Rn p.Jn p.Hn p.Vn p.Sn = Yf q.un q.Rn q.Jn q.Hn q.Vn q.Sn ∧
      p.Sn * W p.un p.Jn p.Hn p.Vn p.Sn + 4 * p.bn * Eterm p.Jn p.Qn p.Hn =
        q.Sn * W q.un q.Jn q.Hn q.Vn q.Sn + 4 * q.bn * Eterm q.Jn q.Qn q.Hn := by
  have c0 := congrFun h 0
  have c1 := congrFun h 1
  have c2 := congrFun h 2
  have c3 := congrFun h 3
  have c4 := congrFun h 4
  have c5 := congrFun h 5
  have c6 := congrFun h 6
  simp only [sevenData] at c0 c1 c2 c3 c4 c5 c6
  simp at c0 c1 c2 c3 c4 c5 c6
  have hfp : p.f ≠ 0 := by have := hp.1.f.1; intro h0; rw [h0] at this; norm_num at this
  have hfq : q.f ≠ 0 := by have := hq.1.f.1; intro h0; rw [h0] at this; norm_num at this
  have eS : p.Sn = q.Sn := by rw [← trace_S p, ← trace_S q]; exact c0
  have eN : p.Nn = q.Nn := by rw [← moment1 p, ← moment1 q]; exact c4
  have hNp : 0 < p.Nn := by
    simp only [Nn, Hn]; have := hp.2; positivity
  have eA : p.An = q.An := by
    have := c5; rw [moment2, moment2, ← eN] at this
    exact mul_left_cancel₀ hNp.ne' this
  have eL : p.Ln = q.Ln := by
    have := c6; rw [moment3, moment3, ← eN, ← eA] at this
    have := mul_left_cancel₀ hNp.ne' this
    linarith
  have eT : 5 * p.un + p.Rn - p.Vn = 5 * q.un + q.Rn - q.Vn := by
    rw [← trace_T', ← trace_T', c1, eS, eA]
  refine ⟨eS, eN, eA, eL, eT, ?_, ?_⟩
  · have a := trace_Y p
    have b := trace_Y q
    rw [← a, ← b, c2, eS, eA, eL]
  · have a := trace_nine p hfp
    have b := trace_nine q hfq
    rw [← a, ← b, c3]

theorem Yf_scale (c u R J H V S : ℝ) :
    Yf (c ^ 2 * u) (c ^ 2 * R) (c ^ 4 * J) (c ^ 2 * H) (c ^ 2 * V) (c * S) =
      c ^ 4 * Yf u R J H V S := by
  simp only [Yf]; ring

theorem W_scale (c u J H V S : ℝ) :
    W (c ^ 2 * u) (c ^ 4 * J) (c ^ 2 * H) (c ^ 2 * V) (c * S) = c ^ 8 * W u J H V S := by
  simp only [W]; ring

theorem Eterm_scale {c J Q H : ℝ} (hc : c ≠ 0) (hH : H ≠ 0) :
    Eterm (c ^ 4 * J) (c ^ 2 * Q) (c ^ 2 * H) = c ^ 8 * Eterm J Q H := by
  simp only [Eterm]; field_simp

/-- Bound of `S` with the unit `λ`: if `λ² H ≤ 1` then `λ S ≤ 2.1·10⁻⁴`. -/
theorem S_small {p : Parameters} (hp : Box p) {lam : ℝ} (hl : 0 < lam)
    (h : lam ^ 2 * p.Hn ≤ 1) : lam * p.Sn ≤ 21 / 100000 := by
  have hf : 0 < p.f := by have := hp.f.1; linarith
  have hx : lam * p.f ≤ 1 := by
    by_contra hc
    push Not at hc
    have : (lam * p.f) ^ 2 ≤ 1 := by simp only [Hn] at h; nlinarith
    nlinarith
  have hab : p.a + p.b ≤ 21 / 100000 := by
    have := hp.a.2; have := hp.b.2; linarith
  have hab0 : 0 ≤ p.a + p.b := by have := hp.a.1; have := hp.b.1; linarith
  have : lam * p.Sn = (lam * p.f) * (p.a + p.b) := by simp only [Sn]; ring
  rw [this]
  calc (lam * p.f) * (p.a + p.b) ≤ 1 * (21 / 100000) :=
        mul_le_mul hx hab hab0 zero_le_one
    _ = 21 / 100000 := by norm_num

/-- `T/H` lies between `20.84 − 2·10⁻⁹` and `27.45`. -/
theorem T_range {lam : ℝ} (hlam : 0 < lam) {r : Parameters} (hr : Box r) (H : ℝ)
    (hH : H = lam ^ 2 * r.Hn) :
    (20.84 - 2e-9 : ℝ) * H ≤ lam ^ 2 * (5 * r.un + r.Rn - r.Vn) ∧
      lam ^ 2 * (5 * r.un + r.Rn - r.Vn) ≤ (27.45 : ℝ) * H := by
  have ht1 := hr.t.1; have ht2 := hr.t.2; have hr1 := hr.r.1; have hr2 := hr.r.2
  have hH0 : 0 ≤ H := by rw [hH]; simp only [Hn]; positivity
  have hv : r.Vn = r.Hn * (r.a * r.b) := by simp only [Vn, Hn]; ring
  have e : lam ^ 2 * (5 * r.un + r.Rn - r.Vn) =
      H * (5 * (4 + r.t ^ 2) + r.r ^ 2 - r.a * r.b) := by
    rw [hH, hv]; simp only [un, Rn]; ring
  have hα0 : 0 ≤ r.a * r.b := mul_nonneg hr.a.1 hr.b.1
  have hα1 : r.a * r.b ≤ 2e-9 := by
    have := mul_le_mul hr.a.2 hr.b.2 hr.b.1 (by norm_num); norm_num at this ⊢; linarith
  rw [e]
  have t2a : (0.16 : ℝ) ≤ r.t ^ 2 := by nlinarith
  have t2b : r.t ^ 2 ≤ 1.44 := by nlinarith
  have r2a : (0.04 : ℝ) ≤ r.r ^ 2 := by nlinarith
  have r2b : r.r ^ 2 ≤ 0.25 := by nlinarith
  have hX1 : (20.84 - 2e-9 : ℝ) ≤ 5 * (4 + r.t ^ 2) + r.r ^ 2 - r.a * r.b := by linarith
  have hX2 : 5 * (4 + r.t ^ 2) + r.r ^ 2 - r.a * r.b ≤ (27.45 : ℝ) := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left hX1 hH0]
  · linarith [mul_le_mul_of_nonneg_left hX2 hH0]

set_option maxHeartbeats 1600000 in
/-- **`th:siete`, injectivity**: assembly of `normalized_eqs`, the change of unit `H̄ = 1` and
`core`. -/
theorem siete_inj {p q : Parameters} (hp : BoxPos p) (hq : BoxPos q)
    (h : p.sevenData = q.sevenData) : p = q := by
  obtain ⟨eS, eN, eA, eL, eT, eY, e9⟩ := normalized_eqs hp hq h
  have hfp : 0 < p.f := by have := hp.1.f.1; linarith
  have hfq : 0 < q.f := by have := hq.1.f.1; linarith
  have hHp : 0 < p.Hn := by simp only [Hn]; positivity
  have hHq : 0 < q.Hn := by simp only [Hn]; positivity
  obtain ⟨lam, hlam, hl2⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ^ 2 * (p.Hn + q.Hn) = 2 := by
    refine ⟨Real.sqrt (2 / (p.Hn + q.Hn)), Real.sqrt_pos.mpr (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have hlne : lam ≠ 0 := hlam.ne'
  -- quantities of each candidate
  have hpa := hp.1.a; have hpb := hp.1.b; have hqa := hq.1.a; have hqb := hq.1.b
  have hαβp : p.a * p.b ≤ 2e-9 := by
    have := mul_le_mul hpa.2 hpb.2 hpb.1 (by norm_num); norm_num at this ⊢; linarith
  have hαβq : q.a * q.b ≤ 2e-9 := by
    have := mul_le_mul hqa.2 hqb.2 hqb.1 (by norm_num); norm_num at this ⊢; linarith
  have hab0p : 0 ≤ p.a * p.b := mul_nonneg hpa.1 hpb.1
  have hab0q : 0 ≤ q.a * q.b := mul_nonneg hqa.1 hqb.1
  -- ranges of T/H for H_range
  obtain ⟨kp1, kp2⟩ := T_range hlam hp.1 _ rfl
  obtain ⟨kq1, kq2⟩ := T_range hlam hq.1 _ rfl
  have hTe : lam ^ 2 * (5 * p.un + p.Rn - p.Vn) = lam ^ 2 * (5 * q.un + q.Rn - q.Vn) := by
    rw [eT]
  have hsum : lam ^ 2 * p.Hn + lam ^ 2 * q.Hn = 2 := by linarith
  obtain ⟨hH1a, hH1b⟩ := H_range hsum kp1 kp2 (by rw [hTe]; exact kq1) (by rw [hTe]; exact kq2)
  obtain ⟨hH2a, hH2b⟩ := H_range (by linarith : lam ^ 2 * q.Hn + lam ^ 2 * p.Hn = 2)
    kq1 kq2 (by rw [← hTe]; exact kp1) (by rw [← hTe]; exact kp2)
  -- bound of S'
  have hS' : lam * p.Sn ≤ 21 / 100000 := by
    rcases le_total (lam ^ 2 * p.Hn) 1 with hc | hc
    · exact S_small hp.1 hlam hc
    · rw [eS]; exact S_small hq.1 hlam (by linarith)
  have hS0 : 0 ≤ lam * p.Sn := by
    simp only [Sn]; have := hpa.1; have := hpb.1; positivity
  -- core
  have hb : ∀ r : Parameters, Box r → lam * r.Sn = lam * p.Sn →
      0 ≤ lam * r.f * r.b ∧ lam * r.f * r.b ≤ lam * p.Sn := by
    intro r hr hrS
    have hf : 0 < r.f := by have := hr.f.1; linarith
    refine ⟨by have := hr.b.1; positivity, ?_⟩
    rw [← hrS]; simp only [Sn]
    have := hr.a.1
    nlinarith [mul_nonneg (mul_pos hlam hf).le this]
  obtain ⟨hb1a, hb1b⟩ := hb p hp.1 rfl
  obtain ⟨hb2a, hb2b⟩ := hb q hq.1 (by rw [eS])
  have hVp : VC (lam * p.Sn) (lam * p.f * p.b) = (lam ^ 2 * p.Hn) * (p.a * p.b) := by
    simp only [VC, Sn, Hn]; ring
  have hVq : VC (lam * p.Sn) (lam * q.f * q.b) = (lam ^ 2 * q.Hn) * (q.a * q.b) := by
    rw [eS]; simp only [VC, Sn, Hn]; ring
  have hVp' : VC (lam * p.Sn) (lam * p.f * p.b) ≤ 3 / 1000000000 := by
    rw [hVp]; have := V_lt (H := lam ^ 2 * p.Hn) (w := p.a * p.b) hH1b hab0p hαβp
    norm_num at this ⊢; linarith
  have hVq' : VC (lam * p.Sn) (lam * q.f * q.b) ≤ 3 / 1000000000 := by
    rw [hVq]; have := V_lt (H := lam ^ 2 * q.Hn) (w := q.a * q.b) hH2b hab0q hαβq
    norm_num at this ⊢; linarith
  -- igualdades escaladas
  have sc : ∀ (r : Parameters) (b : ℝ), b = lam * r.f * r.b → lam * r.Sn = lam * p.Sn →
      uC (lam ^ 2 * r.Hn) r.t = lam ^ 2 * r.un ∧ RC (lam ^ 2 * r.Hn) r.r = lam ^ 2 * r.Rn ∧
      JC (lam ^ 2 * r.Hn) r.t = lam ^ 4 * r.Jn ∧ QC (lam ^ 2 * r.Hn) r.q = lam ^ 2 * r.Qn ∧
      lC (lam ^ 2 * r.Hn) r.q r.r = lam ^ 2 * r.ln ∧
      VC (lam * p.Sn) b = lam ^ 2 * r.Vn := by
    intro r b hb hrS
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [uC, un]; ring
    · simp only [RC, Rn]; ring
    · simp only [JC, Jn]; ring
    · simp only [QC, Qn]; ring
    · simp only [lC, ln]; ring
    · rw [← hrS, hb]; simp only [VC, Sn, Vn]; ring
  obtain ⟨u1, R1, J1, Q1, l1, V1⟩ := sc p _ rfl rfl
  obtain ⟨u2, R2, J2, Q2, l2, V2⟩ := sc q _ rfl (by rw [eS])
  have hH1ne : lam ^ 2 * p.Hn ≠ 0 := by positivity
  have hH2ne : lam ^ 2 * q.Hn ≠ 0 := by positivity
  have hZ : QC (lam ^ 2 * p.Hn) p.q + (lam ^ 2 * p.Hn) / 16 =
      QC (lam ^ 2 * q.Hn) q.q + (lam ^ 2 * q.Hn) / 16 := by
    have zq : p.Zn = q.Zn := by simp only [An] at eA; linarith
    have := congrArg (fun x => lam ^ 2 * x) zq
    simp only [Zn, Qn] at this
    simp only [QC]; linarith
  have hT : 5 * uC (lam ^ 2 * p.Hn) p.t + RC (lam ^ 2 * p.Hn) p.r -
      VC (lam * p.Sn) (lam * p.f * p.b) =
      5 * uC (lam ^ 2 * q.Hn) q.t + RC (lam ^ 2 * q.Hn) q.r -
      VC (lam * p.Sn) (lam * q.f * q.b) := by
    rw [u1, R1, V1, u2, R2, V2]; linear_combination lam ^ 2 * eT
  have hL : (lam ^ 2 * p.Hn) * RC (lam ^ 2 * p.Hn) p.r / 16 +
      uC (lam ^ 2 * p.Hn) p.t * QC (lam ^ 2 * p.Hn) p.q +
      (lam ^ 2 * p.Hn) * lC (lam ^ 2 * p.Hn) p.q p.r =
      (lam ^ 2 * q.Hn) * RC (lam ^ 2 * q.Hn) q.r / 16 +
      uC (lam ^ 2 * q.Hn) q.t * QC (lam ^ 2 * q.Hn) q.q +
      (lam ^ 2 * q.Hn) * lC (lam ^ 2 * q.Hn) q.q q.r := by
    rw [u1, R1, Q1, l1, u2, R2, Q2, l2]
    have := congrArg (fun x => lam ^ 4 * x) eL
    simp only [Ln] at this
    linear_combination this
  have hY : Yf (uC (lam ^ 2 * p.Hn) p.t) (RC (lam ^ 2 * p.Hn) p.r) (JC (lam ^ 2 * p.Hn) p.t)
      (lam ^ 2 * p.Hn) (VC (lam * p.Sn) (lam * p.f * p.b)) (lam * p.Sn) =
      Yf (uC (lam ^ 2 * q.Hn) q.t) (RC (lam ^ 2 * q.Hn) q.r) (JC (lam ^ 2 * q.Hn) q.t)
      (lam ^ 2 * q.Hn) (VC (lam * p.Sn) (lam * q.f * q.b)) (lam * p.Sn) := by
    rw [u1, R1, J1, V1, u2, R2, J2, V2, Yf_scale, Yf_scale]
    have := eY
    rw [← eS] at this
    rw [this]
  have hN : (lam * p.Sn) * W (uC (lam ^ 2 * p.Hn) p.t) (JC (lam ^ 2 * p.Hn) p.t) (lam ^ 2 * p.Hn)
      (VC (lam * p.Sn) (lam * p.f * p.b)) (lam * p.Sn) + 4 * (lam * p.f * p.b) *
      Eterm (JC (lam ^ 2 * p.Hn) p.t) (QC (lam ^ 2 * p.Hn) p.q) (lam ^ 2 * p.Hn) =
      (lam * p.Sn) * W (uC (lam ^ 2 * q.Hn) q.t) (JC (lam ^ 2 * q.Hn) q.t) (lam ^ 2 * q.Hn)
      (VC (lam * p.Sn) (lam * q.f * q.b)) (lam * p.Sn) + 4 * (lam * q.f * q.b) *
      Eterm (JC (lam ^ 2 * q.Hn) q.t) (QC (lam ^ 2 * q.Hn) q.q) (lam ^ 2 * q.Hn) := by
    rw [u1, J1, V1, Q1, u2, J2, V2, Q2, W_scale, Eterm_scale hlne hHp.ne', W_scale,
      Eterm_scale hlne hHq.ne']
    have e9' := e9
    rw [← eS] at e9'
    simp only [bn] at e9'
    linear_combination (lam ^ 9) * e9'
  have hc := core hS0 hS' (by linarith) hH1a hH1b hH2a hH2b
    (by linarith [hp.1.t.1]) (by linarith [hp.1.t.2]) (by linarith [hp.1.q.1])
    (by linarith [hp.1.q.2]) (by linarith [hp.1.r.1]) (by linarith [hp.1.r.2]) hb1a hb1b
    (by linarith [hq.1.t.1]) (by linarith [hq.1.t.2]) (by linarith [hq.1.q.1])
    (by linarith [hq.1.q.2]) (by linarith [hq.1.r.1]) (by linarith [hq.1.r.2]) hb2a hb2b
    hVp' hVq' hZ hT hL hY hN
  obtain ⟨cb, cH, ct, cq, cr⟩ := hc
  -- conclusion
  have hHeq : p.Hn = q.Hn := by
    have := mul_left_cancel₀ (pow_ne_zero 2 hlne) cH; exact this
  have hf : p.f = q.f := by
    simp only [Hn] at hHeq
    exact (pow_left_inj₀ hfp.le hfq.le two_ne_zero).mp hHeq
  have hβ : p.b = q.b := by
    have : lam * p.f * p.b = lam * p.f * q.b := by rw [cb, hf]
    exact mul_left_cancel₀ (mul_pos hlam hfp).ne' this
  have hα : p.a = q.a := by
    have : p.f * (p.a + p.b) = p.f * (q.a + q.b) := by
      have := eS; simp only [Sn] at this; rw [← hf] at this; exact this
    have := mul_left_cancel₀ hfp.ne' this
    linarith
  have hm : p.m = q.m := by
    have : p.f ^ 2 * p.m ^ 2 = p.f ^ 2 * q.m ^ 2 := by
      have := eN; simp only [Nn, Hn] at this; rw [← hf] at this; exact this
    have := mul_left_cancel₀ (pow_ne_zero 2 hfp.ne') this
    exact (pow_left_inj₀ hp.2.le hq.2.le two_ne_zero).mp this
  exact Parameters.ext hf ct cq cr hm hα hβ

end
end Parameters
end GHUX.Spectral
