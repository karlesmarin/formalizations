/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldMoments

/-!
# Criterion for the seven readings to coincide

Reduces the first five readings of the matrix to the mass, one scale and three geometric
polynomials. The last two are equalized separately.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold
open GHUX.Probe GHUX.Probe.Point GHUX.RingMatrix Matrix
open GHUX.Spectral GHUX.Spectral.Parameters GHUX.Activa
noncomputable section

def m0 (p : Parameters) := p.f ^ 2 * p.m ^ 2
def g0 (p : Parameters) := p.f ^ 2 * (1/16 + p.q^2)
def z0 (p : Parameters) := (p.f ^ 2)^2 * W₀ p.q p.r (p.t^2)
def z1 (p : Parameters) := (p.f ^ 2)^3 * W₁ p.q p.r (p.t^2)
def z2 (p : Parameters) := (p.f ^ 2)^4 * W₂ p.q p.r (p.t^2)

theorem matching (p r : Parameters) (hp : InteriorPos p) (hr : InteriorPos r)
    (hm : m0 p = m0 r) (hg : g0 p = g0 r)
    (h0 : z0 p = z0 r) (h1 : z1 p = z1 r) (h2 : z2 p = z2 r)
    (h6 : p.activeMoment 6 = r.activeMoment 6)
    (h7 : p.activeMoment 7 = r.activeMoment 7) :
    sevenPrefix p = sevenPrefix r := by
  let a := pt p hp
  let b := pt r hr
  have em : a.mass = b.mass := hm
  have eg : a.g = b.g := congrArg₂ (· + ·) hm hg
  have e0 : a.W0 = b.W0 := by rw [w0,w0]; exact h0
  have e1 : a.W1 = b.W1 := by rw [w1,w1]; exact h1
  have e2 : a.H^4*W₂ a.q a.r (a.t^2) = b.H^4*W₂ b.q b.r (b.t^2) := h2
  have ef : five a = five b := by unfold five; rw [em,eg,e0,e1,e2]
  funext i
  fin_cases i
  · rw [sevenPrefix, sevenPrefix, read p hp, read r hr]
    change ((physicalMatrix a ^ 2) (Sum.inl 0) (Sum.inl 0)).re = ((physicalMatrix b ^ 2) (Sum.inl 0) (Sum.inl 0)).re
    rw [massSquare, massSquare, em]
  · rw [sevenPrefix, sevenPrefix, read p hp, read r hr]
    change ((physicalMatrix a ^ 4) (Sum.inl 0) (Sum.inl 0)).re = ((physicalMatrix b ^ 4) (Sum.inl 0) (Sum.inl 0)).re
    rw [fourthMoment, fourthMoment, em, eg]
  · rw [sevenPrefix, sevenPrefix, read p hp, read r hr]
    change ((physicalMatrix a ^ 6) (Sum.inl 0) (Sum.inl 0)).re = ((physicalMatrix b ^ 6) (Sum.inl 0) (Sum.inl 0)).re
    rw [sixthMoment, sixthMoment]
    unfold geom3
    rw [em, eg, e0]
  · rw [sevenPrefix, sevenPrefix, read p hp, read r hr]
    change ((physicalMatrix a ^ 8) (Sum.inl 0) (Sum.inl 0)).re = ((physicalMatrix b ^ 8) (Sum.inl 0) (Sum.inl 0)).re
    rw [eighthMoment, eighthMoment]
    unfold geom4
    rw [em, eg, e0, e1]
  · rw [sevenPrefix, sevenPrefix, read p hp, read r hr]
    change ((physicalMatrix a ^ 10) (Sum.inl 0) (Sum.inl 0)).re = ((physicalMatrix b ^ 10) (Sum.inl 0) (Sum.inl 0)).re
    rw [tenth, tenth, ef]
  · exact h6
  · exact h7

end
end GHUX.Fold
