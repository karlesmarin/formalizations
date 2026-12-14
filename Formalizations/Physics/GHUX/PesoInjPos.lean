/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoNewtonR
public import Formalizations.Physics.GHUX.PesoDefs
public import Formalizations.Physics.GHUX.SpectralCore

/-!
# `th:peso` (2), case `S = α+β > 0` (GHU X, T8)

The nine power sums give the prefix of data up to 9 (real Newton); from there on the reading of
scale and centre is reused (`scale_eq`, `shifted_iff`): `D, F, I` and
`β Q` common (centre 9), `Z_a` fixes `Q`, and `β`, `α`, `r`, `m²` are solved for.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters

/-- The first nine power sums give the first nine data. -/
theorem prefix_of_powerSum (p q : Parameters)
    (hS : ∀ k ∈ Finset.Icc 1 9, powerSum p k = powerSum q k) : Prefix p q 9 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => simp [data, raw, center]
    | succ n =>
      have hp' := newton_re p n (by omega)
      have hq' := newton_re q n (by omega)
      have hsum : ∑ i ∈ Finset.range n, powerSum p (i + 1) * p.data (n - i) =
          ∑ i ∈ Finset.range n, powerSum q (i + 1) * q.data (n - i) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [hS (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          ih (n - j) (by omega) (by omega)]
      have h1 := hS (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have : ((n : ℝ) + 1) * p.data (n + 1) = ((n : ℝ) + 1) * q.data (n + 1) := by
        rw [hp', hq', hsum, h1]
      exact mul_left_cancel₀ (by positivity) this

/-- Case `S > 0` of `th:peso` (2). -/
theorem peso2_inj_pos (p q : Parameters) (hp : Box p) (hq : Box q) (hZ : p.Za = q.Za)
    (hS : ∀ k ∈ Finset.Icc 1 9, powerSum p k = powerSum q k) (hpos : 0 < p.a + p.b) :
    SameCoordIns p q := by
  have hd := prefix_of_powerSum p q hS
  have hs : 0 < p.s := hpos
  have H := scale_eq hp hq hs fun i hi => hd i (by omega)
  have he := (shifted_iff (by decide : 9 ≤ 13) H.f hq.fpos.ne' (hcenter H)).mp hd
  have hh := hsquare H
  have ha := hcenter H
  have hD : p.D = q.D := by
    have e := he 2 (by decide)
    rw [center,center,H.v] at e
    exact add_right_cancel e
  have hF : p.F = q.F := by
    have e := he 4 (by decide)
    rw [center,center,H.v,hD,hh] at e
    exact add_right_cancel e
  have hI : p.I = q.I := by
    have e := he 6 (by decide)
    rw [center,center,H.v,hD,hF,hh] at e
    exact mul_right_cancel₀ hq.hpos.ne' (sub_right_inj.mp (add_right_cancel e))
  have hdir : p.b*p.Q = q.b*q.Q := by
    have e := he 9 (by decide)
    rw [center,center,H.s,hD,hF,hI,hh,ha] at e
    apply mul_right_cancel₀ (show 4*q.h^2 ≠ 0 from (mul_pos (by norm_num) (pow_pos hq.hpos 2)).ne')
    linear_combination -e
  -- Q common by Z_a
  have sq : p.Q = q.Q := by
    unfold Za at hZ
    rw [H.f] at hZ
    have hf2 : q.f ^ 2 ≠ 0 := (pow_pos hq.fpos 2).ne'
    have := mul_left_cancel₀ hf2 hZ
    unfold Q
    linarith
  have hq₁ : p.q = q.q := by
    unfold Q at sq
    nlinarith only [sq,hp.qpos,hq.qpos]
  have hmix : p.v*p.Q = q.v*q.Q := by rw [H.v, sq]
  have H' : SameCore p q := ⟨H, hD, hF, hI, hdir, hmix⟩
  obtain ⟨hA, hB⟩ := read_ab hp hq H'
  have hi := H'.I
  rw [I,I,P,P,← sq,← hq₁,R,R] at hi
  have hq₂ : 0 < 8-p.Q := by
    have hu := pow_le_pow_left₀ hp.qpos.le hp.q.2 2
    unfold Q
    linarith only [hu]
  have hr : p.r = q.r := by
    apply mul_right_cancel₀ (add_pos (mul_pos hq₂ (add_pos hp.rpos hq.rpos)) hp.qpos).ne'
    linear_combination hi
  have hd2 := H'.D
  rw [D,D,P,P,← sq,← hcenter H,R,R,← hr] at hd2
  have hm : p.m ^ 2 = q.m ^ 2 := by
    unfold N at hd2
    linarith only [hd2]
  exact ⟨⟨H.f, H.t, hq₁, hr, hm⟩, hA, hB⟩

end GHUX.Spectral.Peso
