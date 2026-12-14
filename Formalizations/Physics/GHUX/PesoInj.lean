/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDefs
public import Formalizations.Physics.GHUX.PesoDet4

/-!
# Injectivity of `phi` on `ConsBox` (GHU X, T8)

Rescaling of two points with the same data to `H` of mean one (`phi` is homogeneous:
`z₀` scales with `s`, `m₅` with `s`, `m₄` with `s²`, `m₃` with `s³`, `m₂` with `s⁴`) and
application of `Cd.core`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral.Parameters (phi)

theorem phi_comp (f t q r n : ℝ) :
    phi ![f, t, q, r, n] 0 = z0 (f ^ 2) q ∧ phi ![f, t, q, r, n] 1 = m5 (f ^ 2) t q r n ∧
    phi ![f, t, q, r, n] 2 = m4 (f ^ 2) t q r n ∧ phi ![f, t, q, r, n] 3 = m3 (f ^ 2) t q r n ∧
    phi ![f, t, q, r, n] 4 = m2 (f ^ 2) t q r n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [phi, z0, m5, m4, m3, m2, D0, F0, I0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

theorem z0_scale (s H q : ℝ) : z0 (s * H) q = s * z0 H q := by simp only [z0]; ring
theorem m5_scale (s H t q r n : ℝ) : m5 (s * H) t q r n = s * m5 H t q r n := by
  simp only [m5]; ring
theorem m4_scale (s H t q r n : ℝ) : m4 (s * H) t q r n = s ^ 2 * m4 H t q r n := by
  simp only [m4]; ring
theorem m3_scale (s H t q r n : ℝ) : m3 (s * H) t q r n = s ^ 3 * m3 H t q r n := by
  simp only [m3]; ring
theorem m2_scale (s H t q r n : ℝ) : m2 (s * H) t q r n = s ^ 4 * m2 H t q r n := by
  simp only [m2]; ring

theorem tr_of (H t q r n : ℝ) :
    H * (5 * (4 + t ^ 2) + r ^ 2 + n) = -(m5 H t q r n + z0 H q) := by
  simp only [m5, z0, D0]; ring

/-- Injectivity of the data in coordinates `(H, t, q, r, n)` with `H = f²`. -/
theorem data_inj (H1 t1 q1 r1 n1 H2 t2 q2 r2 n2 : ℝ) (h1 : 0 < H1) (h2 : 0 < H2)
    (ht1 : (2/5:ℝ) ≤ t1) (ht1' : t1 ≤ 6/5) (hq1 : (1/10:ℝ) ≤ q1) (hq1' : q1 ≤ 2/5)
    (hr1 : (1/5:ℝ) ≤ r1) (hr1' : r1 ≤ 1/2) (hn1 : 0 ≤ n1) (hn1' : n1 ≤ 1/625)
    (ht2 : (2/5:ℝ) ≤ t2) (ht2' : t2 ≤ 6/5) (hq2 : (1/10:ℝ) ≤ q2) (hq2' : q2 ≤ 2/5)
    (hr2 : (1/5:ℝ) ≤ r2) (hr2' : r2 ≤ 1/2) (hn2 : 0 ≤ n2) (hn2' : n2 ≤ 1/625)
    (e1 : z0 H1 q1 = z0 H2 q2) (e5 : m5 H1 t1 q1 r1 n1 = m5 H2 t2 q2 r2 n2)
    (e4 : m4 H1 t1 q1 r1 n1 = m4 H2 t2 q2 r2 n2) (e3 : m3 H1 t1 q1 r1 n1 = m3 H2 t2 q2 r2 n2)
    (e2 : m2 H1 t1 q1 r1 n1 = m2 H2 t2 q2 r2 n2) :
    H1 = H2 ∧ t1 = t2 ∧ q1 = q2 ∧ r1 = r2 ∧ n1 = n2 := by
  have hsum : 0 < H1 + H2 := by linarith
  set s : ℝ := 2 / (H1 + H2) with hs_def
  have hs0 : 0 < s := by positivity
  have hsH : s * H1 + s * H2 = 2 := by rw [hs_def]; field_simp
  have hH1 : 0 < s * H1 := by positivity
  have hH2 : 0 < s * H2 := by positivity
  have c : Cd (s * H1) t1 q1 r1 n1 (s * H2) t2 q2 r2 n2 :=
    { hs := hsH, H1p := hH1, H2p := hH2, t1l := ht1, t1u := ht1', t2l := ht2, t2u := ht2',
      q1l := hq1, q1u := hq1', q2l := hq2, q2u := hq2', r1l := hr1, r1u := hr1',
      r2l := hr2, r2u := hr2', n1l := hn1, n1u := hn1', n2l := hn2, n2u := hn2',
      tr := by
        rw [tr_of, tr_of, z0_scale, z0_scale, m5_scale, m5_scale, e1, e5] }
  have hc := c.core
    (by rw [z0_scale, z0_scale, e1])
    (by rw [m5_scale, m5_scale, e5]) (by rw [m4_scale, m4_scale, e4])
    (by rw [m3_scale, m3_scale, e3]) (by rw [m2_scale, m2_scale, e2])
  obtain ⟨hU, -, hHH, hQQ, hRR, hNN⟩ := hc
  simp only [dif, ptOf] at hU hHH hQQ hRR hNN
  have hHe : H1 = H2 := by
    have : s * H2 - s * H1 = 0 := hHH
    have : s * (H2 - H1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hs0.ne'
    linarith
  subst hHe
  have hq : 0 < q1 := by linarith
  have hr : 0 < r1 := by linarith
  have hq2p : 0 < q2 := by linarith
  have hr2p : 0 < r2 := by linarith
  have ht : 0 < t1 := by linarith
  have ht2p : 0 < t2 := by linarith
  have hsH1 : s * H1 ≠ 0 := hH1.ne'
  have hQ' : q1 ^ 2 = q2 ^ 2 := by
    have : s * H1 * (q2 ^ 2 - q1 ^ 2) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hsH1
    linarith
  have hR' : r1 ^ 2 = r2 ^ 2 := by
    have : s * H1 * (r2 ^ 2 - r1 ^ 2) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hsH1
    linarith
  have hN' : n1 = n2 := by
    have : s * H1 * (n2 - n1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hsH1
    linarith
  have hT' : t1 ^ 2 = t2 ^ 2 := by
    have : s * H1 * (t2 ^ 2 - t1 ^ 2) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hsH1
    linarith
  refine ⟨rfl, ?_, ?_, ?_, hN'⟩
  · exact (sq_eq_sq₀ ht.le ht2p.le).mp hT'
  · exact (sq_eq_sq₀ hq.le hq2p.le).mp hQ'
  · exact (sq_eq_sq₀ hr.le hr2p.le).mp hR'

open GHUX.Spectral.Parameters (coord ConsBox) in
/-- First part of `lem:peso`: injectivity of `phi` on `ConsBox`. -/
theorem phi_injOn : Set.InjOn phi ConsBox := by
  rintro x ⟨p, hp, -, rfl⟩ y ⟨q, hq, -, rfl⟩ h
  have hc : ∀ p : Parameters, coord p = ![p.f, p.t, p.q, p.r, p.m ^ 2] := fun p => rfl
  rw [hc, hc] at h ⊢
  have c1 := phi_comp p.f p.t p.q p.r (p.m ^ 2)
  have c2 := phi_comp q.f q.t q.q q.r (q.m ^ 2)
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  rw [c1.1, c2.1] at e0
  rw [c1.2.1, c2.2.1] at e1
  rw [c1.2.2.1, c2.2.2.1] at e2
  rw [c1.2.2.2.1, c2.2.2.2.1] at e3
  rw [c1.2.2.2.2, c2.2.2.2.2] at e4
  obtain ⟨hf1, -⟩ := hp.f
  obtain ⟨hf2, -⟩ := hq.f
  obtain ⟨ht1, ht1'⟩ := hp.t
  obtain ⟨ht2, ht2'⟩ := hq.t
  obtain ⟨hq1, hq1'⟩ := hp.q
  obtain ⟨hq2, hq2'⟩ := hq.q
  obtain ⟨hr1, hr1'⟩ := hp.r
  obtain ⟨hr2, hr2'⟩ := hq.r
  obtain ⟨hm1, hm1'⟩ := hp.m
  obtain ⟨hm2, hm2'⟩ := hq.m
  have := data_inj (p.f ^ 2) p.t p.q p.r (p.m ^ 2) (q.f ^ 2) q.t q.q q.r (q.m ^ 2)
    (by positivity) (by positivity) ht1 ht1' hq1 hq1' hr1 hr1' (by positivity)
    (by nlinarith) ht2 ht2' hq2 hq2' hr2 hr2' (by positivity) (by nlinarith) e0 e1 e2 e3 e4
  obtain ⟨hH, ht, hq', hr, hn⟩ := this
  have hf : p.f = q.f := by
    have := (sq_eq_sq₀ (by linarith) (by linarith)).mp hH
    exact this
  rw [hf, ht, hq', hr, hn]

end GHUX.Spectral.Peso
