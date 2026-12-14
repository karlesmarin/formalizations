/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDual5

/-!
# `th:peso` (2), `S > 0`: scale (GHU X, T8)

Dual version of `scale_eq` (`GHUX.SpectralScale`): equal data `d₁,…,d₇` fix `f, t, α+β, αβ`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral

noncomputable section

local notation "ι" => (TrivSqZeroExt.inl : ℝ → Dn)

theorem scale_dual (p : Parameters) (hp : Box p) (hpos : 0 < p.a + p.b)
    (f t q r N a b : Dn) (hf : ϖ f = p.f) (ht : ϖ t = p.t)
    (hd : ∀ k, 1 ≤ k → k ≤ 9 → dd f t q r N a b k =
      dd (ι p.f) (ι p.t) (ι p.q) (ι p.r) (ι (p.m ^ 2)) (ι p.a) (ι p.b) k) :
    f = ι p.f ∧ t = ι p.t ∧ a + b = ι p.a + ι p.b ∧ a * b = ι p.a * ι p.b := by
  have hfp := hp.fpos
  have htp := hp.tpos
  have hh36 := hp.hbound
  have hv5 := hp.vbound
  have hv0 : 0 ≤ p.v := mul_nonneg hp.a.1 hp.b.1
  have hh0 := hp.hpos
  unfold Parameters.h at hh36 hh0
  unfold Parameters.v at hv5 hv0
  have d1 := hd 1 (by norm_num) (by norm_num)
  have d2 := hd 2 (by norm_num) (by norm_num)
  have d3 := hd 3 (by norm_num) (by norm_num)
  have d4 := hd 4 (by norm_num) (by norm_num)
  have d5 := hd 5 (by norm_num) (by norm_num)
  have d6 := hd 6 (by norm_num) (by norm_num)
  have d7 := hd 7 (by norm_num) (by norm_num)
  have hu1 : ϖ (dd (ι p.f) (ι p.t) (ι p.q) (ι p.r) (ι (p.m ^ 2)) (ι p.a) (ι p.b) 1) ≠ 0 := by
    rw [read1R, map_neg, map_mul, map_add, ϖ_inl, ϖ_inl, ϖ_inl]
    have := mul_pos hfp hpos
    intro h
    linarith
  -- U
  have hU : Uf f t a b = Uf (ι p.f) (ι p.t) (ι p.a) (ι p.b) := by
    apply cancel hu1
    have h3 := read3U f t q r N a b
    have h3' := read3U (ι p.f) (ι p.t) (ι p.q) (ι p.r) (ι (p.m ^ 2)) (ι p.a) (ι p.b)
    rw [d3, d1, d2] at h3
    linear_combination h3' - h3
  -- K
  have hK : Kf f t a b = Kf (ι p.f) (ι p.t) (ι p.a) (ι p.b) := by
    apply cancel hu1
    have h5 := read5U f t q r N a b
    have h5' := read5U (ι p.f) (ι p.t) (ι p.q) (ι p.r) (ι (p.m ^ 2)) (ι p.a) (ι p.b)
    rw [d5, d1, d4, d3, hU] at h5
    linear_combination h5' - h5
  -- Sh
  have hKu : ϖ (Kf (ι p.f) (ι p.t) (ι p.a) (ι p.b)) ≠ 0 := by
    simp only [Kf, map_mul, map_pow, map_sub, map_ofNat, ϖ_inl]
    have h1 : 0 < p.f ^ 2 := by positivity
    have h2 : 0 < p.t ^ 2 := by positivity
    have h3 : 0 < 8 * p.f ^ 2 - p.f ^ 2 * (p.a * p.b) := by nlinarith
    exact (mul_pos (mul_pos h1 h2) h3).ne'
  have hSh : Shf f t = Shf (ι p.f) (ι p.t) := by
    have h7 := read7U f t q r N a b
    have h7' := read7U (ι p.f) (ι p.t) (ι p.q) (ι p.r) (ι (p.m ^ 2)) (ι p.a) (ι p.b)
    rw [d7, d1, d6, d5, d3, hU, hK] at h7
    have hkd : ϖ (Kf (ι p.f) (ι p.t) (ι p.a) (ι p.b) *
        dd (ι p.f) (ι p.t) (ι p.q) (ι p.r) (ι (p.m ^ 2)) (ι p.a) (ι p.b) 1) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hKu hu1
    apply cancel hkd
    linear_combination h7' - h7
  have hV : Vf f a b = Vf (ι p.f) (ι p.a) (ι p.b) := by
    have := hU
    rw [Uf_eq, Uf_eq, hSh] at this
    linear_combination -this
  -- Y
  have hY : Yf f t = Yf (ι p.f) (ι p.t) := by
    have hK2 := hK
    rw [Kf_eq, Kf_eq, hSh, hV] at hK2
    have hu : ϖ (2 * Shf (ι p.f) (ι p.t) - Vf (ι p.f) (ι p.a) (ι p.b)
        - 2 * (Yf f t + Yf (ι p.f) (ι p.t))) ≠ 0 := by
      simp only [Shf, Vf, Yf, map_mul, map_pow, map_sub, map_add, map_ofNat, ϖ_inl, hf, ht]
      have h1 : 0 < p.f ^ 2 := by positivity
      have : 0 < p.f ^ 2 * (8 - 2 * p.t ^ 2 - p.a * p.b) := mul_pos h1 (by nlinarith)
      intro h
      nlinarith
    apply cancel hu
    linear_combination hK2
  -- f
  have hf2 : f ^ 2 = ι p.f ^ 2 := by
    have h4 : (4 : Dn) * f ^ 2 = 4 * ι p.f ^ 2 := by
      have := hSh
      have h' := hY
      simp only [Shf, Yf] at this h'
      linear_combination this - h'
    exact cancel (u := 4) (by rw [map_ofNat]; norm_num) h4
  have hf' : f = ι p.f := by
    have hu : ϖ (f + ι p.f) ≠ 0 := by
      rw [map_add, hf, ϖ_inl]
      intro h
      linarith
    apply cancel hu
    linear_combination hf2
  subst hf'
  have hfsq : ϖ (ι p.f ^ 2) ≠ 0 := by
    rw [map_pow, ϖ_inl]
    positivity
  have ht2 : t ^ 2 = ι p.t ^ 2 := by
    apply cancel hfsq
    have := hY
    simp only [Yf] at this
    linear_combination this
  have ht' : t = ι p.t := by
    have hu : ϖ (t + ι p.t) ≠ 0 := by
      rw [map_add, ht, ϖ_inl]
      intro h
      linarith
    apply cancel hu
    linear_combination ht2
  have hab : a * b = ι p.a * ι p.b := by
    apply cancel hfsq
    have := hV
    simp only [Vf] at this
    linear_combination this
  have hs : a + b = ι p.a + ι p.b := by
    have hfu : ϖ (ι p.f) ≠ 0 := by
      rw [ϖ_inl]
      exact hfp.ne'
    apply cancel hfu
    have e := d1
    rw [read1R, read1R] at e
    linear_combination -e
  exact ⟨rfl, ht', hs, hab⟩

end

end GHUX.Spectral.Peso
