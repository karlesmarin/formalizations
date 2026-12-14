/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeBaseline7
public import Formalizations.Physics.GHUX.ProbeBaseline8

/-!
# Variation of the normalized reference moments

The reference moments divided by the first moment are polynomials of the geometry. Their control
avoids a second division by the square of the portal when subtracting the reference.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Matrix RingMatrix Point

theorem finiteKnown {ι : Type} [Fintype ι] {c : Cost Point} (u : ι → Point → ℝ)
    (hu : ∀ i, Known c (u i)) : Known c (fun p => ∑ i, u i p) := by
  classical
  have b (s : Finset ι) : Known c (fun p => ∑ i ∈ s, u i p) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Known.const c 0
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hu i).add ih
  exact b Finset.univ

theorem refFormula {n : ℕ} (p : Point) (v : Point → Site → ℝ) (nn : 1 ≤ n)
    (h : ∀ i, (physicalMatrix (withoutInsertions p) ^ n) (Sum.inl 0) i =
        (p.f : ℂ)^n * p.m * (v p i : ℂ)) :
    realMoment (withoutInsertions p) (n+n) / p.mass =
      p.f^(n+n-2)*(∑ i, v p i^2) := by

  have hp : p.mass ≠ 0 := (massPos p).ne'
  rw [realMoment,powerPair]
  simp_rw [h]
  have fact :
      (∑ i : Site, ((p.f : ℂ)^n*p.m*(v p i : ℂ))*((p.f : ℂ)^n*p.m*(v p i : ℂ))) =
      ((p.f^(n+n) * p.m^2 * (∑ i : Site, v p i^2) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  rw [fact,Complex.ofReal_re,div_eq_iff hp,Point.mass,H]
  conv_lhs => rw [show n+n = n+n-2+2 by omega,pow_add]
  ring

theorem reference7 {c : Cost Point} (g : Geometry c) :
    Known c (fun p => realMoment (withoutInsertions p) 14 / p.mass) := by
  have q : Known c (fun p => ∑ i : Site, unitRow7 p i^2) :=
    finiteKnown _ (fun i => (knownUnit7 g i).pow 2)
  exact ((g.ff.pow 12).mul q).replace (fun p =>
    (refFormula p unitRow7 (by decide : 1 ≤ 7) (fun i => (activeRow7 _ i).trans (rowFactor7 p i))).symm)

theorem reference8 {c : Cost Point} (g : Geometry c) :
    Known c (fun p => realMoment (withoutInsertions p) 16 / p.mass) := by
  have q : Known c (fun p => ∑ i : Site, unitRow8 p i^2) :=
    finiteKnown _ (fun i => (knownUnit8 g i).pow 2)
  exact ((g.ff.pow 14).mul q).replace (fun p =>
    (refFormula p unitRow8 (by decide : 1 ≤ 8) (fun i => (activeRow8 _ i).trans (rowFactor8 p i))).symm)

end
end GHUX.Probe
