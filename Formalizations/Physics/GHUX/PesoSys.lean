/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoLink

/-!
# From the relations `ΔC_i` to the formulas for `Δg`, `ΔI` and the second row (GHU X, T8)

Lemma at the level of atoms (`ua, ub, va, vb, Ba, Bb, ga, gb, Ia, Ib`): the four difference
relations of `rels` give `Δg = -5B̄δ - 5ω/2`, the formula for `ΔI` and `-Wδ + Zω = 0`
(`cotasactivas.tex`, lines 55-58 and 84).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

theorem sys_atoms (ua ub va vb Ba Bb ga gb Ia Ib : ℝ) (hv : (va + vb) / 2 ≠ 0)
    (R5 : Bb - Ba = (ub - ua) * 6)
    (R4 : (-gb - 5 * vb / 2) - (-ga - 5 * va / 2) = (ub - ua) * (5 * ((Bb + Ba) / 2)))
    (R3 : (-5 / 2 * vb * Bb - vb * Ib / 8) - (-5 / 2 * va * Ba - va * Ia / 8)
      = (ub - ua) * (4 * (((-gb - 5 * vb / 2) + (-ga - 5 * va / 2)) / 2) - 10 * (ub - ua) ^ 2))
    (R2 : (5 / 4 * vb ^ 2 + 3 / 2 * vb * gb) - (5 / 4 * va ^ 2 + 3 / 2 * va * ga)
      = (ub - ua) * (3 * (((-5 / 2 * vb * Bb - vb * Ib / 8) + (-5 / 2 * va * Ba - va * Ia / 8)) / 2)
        - 5 * ((Bb + Ba) / 2) * (ub - ua) ^ 2)) :
    gb - ga = dgF ((Ba + Bb) / 2) (ub - ua) (vb - va) ∧
    Ib - Ia = dIF ((va + vb) / 2) ((Ba + Bb) / 2) ((ga + gb) / 2) ((Ia + Ib) / 2) (ub - ua) (vb - va) ∧
    -(Wcoef (vIF ((va + vb) / 2) ((Ia + Ib) / 2) (vb - va)
        (dIF ((va + vb) / 2) ((Ba + Bb) / 2) ((ga + gb) / 2) ((Ia + Ib) / 2) (ub - ua) (vb - va)))
        ((va + vb) / 2) ((Ba + Bb) / 2) ((ub - ua) ^ 2 / ((va + vb) / 2))) * (ub - ua)
      + Zcoef (((ga + gb) / 2) / ((va + vb) / 2)) ((ub - ua) ^ 2 / ((va + vb) / 2)) * (vb - va) = 0 := by
  obtain ⟨u, δ, rfl, rfl⟩ : ∃ u δ, ua = u - δ / 2 ∧ ub = u + δ / 2 :=
    ⟨(ua + ub) / 2, ub - ua, by ring, by ring⟩
  obtain ⟨V, ω, rfl, rfl⟩ : ∃ V ω, va = V - ω / 2 ∧ vb = V + ω / 2 :=
    ⟨(va + vb) / 2, vb - va, by ring, by ring⟩
  obtain ⟨g, dg, rfl, rfl⟩ : ∃ g dg, ga = g - dg / 2 ∧ gb = g + dg / 2 :=
    ⟨(ga + gb) / 2, gb - ga, by ring, by ring⟩
  obtain ⟨I, dI, rfl, rfl⟩ : ∃ I dI, Ia = I - dI / 2 ∧ Ib = I + dI / 2 :=
    ⟨(Ia + Ib) / 2, Ib - Ia, by ring, by ring⟩
  obtain ⟨B, rfl, rfl⟩ : ∃ B, Ba = B - 3 * δ ∧ Bb = B + 3 * δ :=
    ⟨(Ba + Bb) / 2, by linarith, by linarith⟩
  have hV : V ≠ 0 := by
    have : (V - ω / 2 + (V + ω / 2)) / 2 = V := by ring
    rwa [this] at hv
  have e1 : (V - ω / 2 + (V + ω / 2)) / 2 = V := by ring
  have e2 : (B - 3 * δ + (B + 3 * δ)) / 2 = B := by ring
  have e3 : (g - dg / 2 + (g + dg / 2)) / 2 = g := by ring
  have e4 : (I - dI / 2 + (I + dI / 2)) / 2 = I := by ring
  have e5 : (u + δ / 2 - (u - δ / 2)) = δ := by ring
  have e6 : (V + ω / 2 - (V - ω / 2)) = ω := by ring
  have e7 : (g + dg / 2 - (g - dg / 2)) = dg := by ring
  have e8 : (I + dI / 2 - (I - dI / 2)) = dI := by ring
  simp only [e1, e2, e3, e4, e5, e6, e7, e8]
  have hdg : dg = dgF B δ ω := dg_C4 V B g δ ω dg (by linear_combination R4)
  have hdI : dI = dIF V B g I δ ω := dI_C3 V B g I δ ω dI hV (by linear_combination R3)
  refine ⟨hdg, hdI, ?_⟩
  have := fila2 V B g I δ ω hV (by
    unfold dC2F c3midF vIF
    rw [← hdI, ← hdg]
    linear_combination R2)
  exact this

/-- First row of the system for a `Pair`: `X δ + Y ω = 0` with the means and coefficients of the
appendix (`cotasactivas.tex`, lines 66-82). -/
theorem row1 {a b : Pt} (h : Pair a b) (hK : 8 + Kc a b ≠ 0) (hD : 8 - mean Pt.u a b ≠ 0)
    (hdg : dif Pt.g a b = dgF (mean Pt.B a b) (dif Pt.u a b) (dif Pt.v a b))
    (hdI : dif Pt.I a b = dIF (mean Pt.v a b) (mean Pt.B a b) (mean Pt.g a b) (mean Pt.I a b)
      (dif Pt.u a b) (dif Pt.v a b)) :
    let lm := lam (mean Pt.u a b) (Kc a b) (mean Pt.R a b) (mean Pt.N a b)
    let mu' := mu (mean Pt.l a b) (mean Pt.J a b) lm (Kc a b) (Tc a b) (mean Pt.R a b) (mean Pt.N a b)
    Xcoef (Acoef lm (Kc a b) (mean Pt.P a b) mu' (8 - mean Pt.u a b)) lm
        (mean Pt.g a b / mean Pt.v a b) (dif Pt.u a b ^ 2 / mean Pt.v a b) * dif Pt.u a b
      + Ycoef lm (mean Pt.B a b) (mean Pt.I a b) (mean Pt.v a b) mu' (8 - mean Pt.u a b)
        * dif Pt.v a b = 0 := by
  intro lm mu'
  have hB : mean Pt.B a b = mean Pt.u a b - mean Pt.P a b - mean Pt.N a b - 1 / 16 := by
    simp only [mean, Pt.B]; linarith [h.hH]
  have hlm : lm * (8 + Kc a b) = mean Pt.u a b + Kc a b + mean Pt.R a b - mean Pt.N a b := by
    simp only [lm, lam]; field_simp
  have hdH : dif Pt.H a b = (dif Pt.u a b - dif Pt.v a b / 8) / (8 - mean Pt.u a b) := by
    rw [eq_div_iff hD]; exact h.dH_eq
  have E := eliminacion (dif Pt.I a b) (dif Pt.g a b) (dif Pt.R a b) (dif Pt.H a b) (dif Pt.u a b)
    (mean Pt.u a b) (Kc a b) (Tc a b) (mean Pt.R a b) (mean Pt.N a b) (mean Pt.P a b)
    (mean Pt.l a b) (mean Pt.J a b) hK h.dI_geo h.dg_geo
  exact fila1 (mean Pt.u a b) (mean Pt.P a b) (mean Pt.R a b) (mean Pt.N a b) (mean Pt.B a b)
    (mean Pt.g a b) (mean Pt.I a b) (mean Pt.v a b) (dif Pt.g a b) (dif Pt.I a b) (dif Pt.H a b)
    (dif Pt.u a b) (dif Pt.v a b) lm mu' (Kc a b) (8 - mean Pt.u a b) hB hlm hdg hdI hdH E

end GHUX.Spectral.Peso
