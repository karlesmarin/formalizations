/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDual6

/-!
# `th:peso` (2), `S > 0`: centre and insertions (GHU X, T8)

Dual version of `read_core` and `identifiable` (`GHUX.SpectralCore`): with `f, t, α+β, αβ` fixed,
`D, F, I, βQ` are read from the data and `q, r, m², β, α` remain.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral

noncomputable section

local notation "ι" => (TrivSqZeroExt.inl : ℝ → Dn)

theorem core_pos (p : Parameters) (hp : Box p) (hpos : 0 < p.a + p.b)
    (f t q r N a b : Dn) (hf : ϖ f = p.f) (ht : ϖ t = p.t) (hq : ϖ q = p.q) (hr : ϖ r = p.r)
    (hZ : ZR f q = ZR (ι p.f) (ι p.q))
    (hd : ∀ k, 1 ≤ k → k ≤ 9 → dd f t q r N a b k =
      dd (ι p.f) (ι p.t) (ι p.q) (ι p.r) (ι (p.m ^ 2)) (ι p.a) (ι p.b) k) :
    f = ι p.f ∧ t = ι p.t ∧ q = ι p.q ∧ r = ι p.r ∧ N = ι (p.m ^ 2) ∧ a = ι p.a ∧
      b = ι p.b := by
  have hfp := hp.fpos
  have htp := hp.tpos
  have hqp := hp.qpos
  have hrp := hp.rpos
  obtain ⟨rfl, ht', hs, hv⟩ := scale_dual p hp hpos f t q r N a b hf ht hd
  subst ht'
  have hfsq : ϖ (ι p.f ^ 2) ≠ 0 := by
    rw [map_pow, ϖ_inl]
    positivity
  -- q
  have hq2 : q ^ 2 = ι p.q ^ 2 := by
    apply cancel hfsq
    simp only [ZR] at hZ
    linear_combination hZ
  have hq' : q = ι p.q := by
    have hu : ϖ (q + ι p.q) ≠ 0 := by
      rw [map_add, hq, ϖ_inl]
      intro h
      linarith
    apply cancel hu
    linear_combination hq2
  subst hq'
  -- centres
  have hraw : ∀ k ≤ 9, rawR (AR (ι p.t)) (cR (ι p.t) (ι p.q) r N (ι p.a + ι p.b)
      (ι p.a * ι p.b) b) k = rawR (AR (ι p.t)) (cR (ι p.t) (ι p.q) (ι p.r) (ι (p.m ^ 2))
      (ι p.a + ι p.b) (ι p.a * ι p.b) (ι p.b)) k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [rawR, cR]
    · have e := hd k hk1 hk
      simp only [dd, dataR] at e
      rw [hs, hv] at e
      apply cancel (u := ι p.f ^ k)
      · rw [map_pow, ϖ_inl]
        positivity
      · exact e
  have hc := centers_eq _ _ _ hraw
  have c2 := hc 2 (by norm_num)
  have c4 := hc 4 (by norm_num)
  have c6 := hc 6 (by norm_num)
  have c9 := hc 9 (by norm_num)
  simp only [cR] at c2 c4 c6 c9
  have hD : DR (ι p.t) (ι p.q) r N = DR (ι p.t) (ι p.q) (ι p.r) (ι (p.m ^ 2)) := by
    linear_combination c2
  have hF : FR (ι p.t) (ι p.q) r N = FR (ι p.t) (ι p.q) (ι p.r) (ι (p.m ^ 2)) := by
    rw [hD] at c4
    linear_combination c4
  have hth : ϖ (ι p.t ^ 2) ≠ 0 := by
    rw [map_pow, ϖ_inl]
    positivity
  have hI : IR (ι p.q) r = IR (ι p.q) (ι p.r) := by
    apply cancel hth
    rw [hD, hF] at c6
    linear_combination -c6
  have hr' : r = ι p.r := by
    have hu : ϖ ((8 - ι p.q ^ 2) * (r + ι p.r) + ι p.q) ≠ 0 := by
      simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, hr, ϖ_inl]
      have hq1 := hp.q.2
      have : p.q ^ 2 ≤ 4 / 25 := by nlinarith [hp.q.1, hp.q.2]
      have h2 : 0 < (8 - p.q ^ 2) * (p.r + p.r) := mul_pos (by linarith) (by linarith)
      intro h
      linarith
    apply cancel hu
    simp only [IR] at hI
    linear_combination hI
  subst hr'
  have hN : N = ι (p.m ^ 2) := by
    simp only [DR] at hD
    linear_combination -hD
  subst hN
  have hbq : b = ι p.b := by
    have hu : ϖ (4 * ι p.q ^ 2 * (ι p.t ^ 2) ^ 2) ≠ 0 := by
      simp only [map_mul, map_pow, map_ofNat, ϖ_inl]
      positivity
    apply cancel hu
    rw [hD, hF, hI] at c9
    linear_combination -c9
  subst hbq
  have ha : a = ι p.a := by
    have := hs
    linear_combination this
  exact ⟨rfl, rfl, rfl, rfl, rfl, ha, rfl⟩

end

end GHUX.Spectral.Peso
