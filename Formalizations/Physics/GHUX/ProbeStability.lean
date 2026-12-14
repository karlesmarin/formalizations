/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeGeometryCost

/-!
# Global stability of the seven even observables

The two high moments are normalized by the portal only once. Subtracting the reference and
dividing by the normalized path preserves the bound. A single inverse-quadratic factor is obtained
for the geometry and the three entries of the breaking.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Point

theorem flatCorrections : Known (flat Point) F7 ∧ Known (flat Point) F8 := by
  let kc := Known.const (flat Point)
  have ka : Known (flat Point) a := flatKnown
    ⟨1/5000,by norm_num,fun p => by rw [abs_of_nonneg p.ha.1]; exact p.ha.2⟩
  have kb : Known (flat Point) b := flatKnown
    ⟨1/100000,by norm_num,fun p => by rw [abs_of_nonneg p.hb.1]; exact p.hb.2⟩
  have ks : Known (flat Point) s := ka.add kb
  have x : Known (flat Point) X := kb.pow 2
  have y : Known (flat Point) Y := ks.pow 2
  have z : Known (flat Point) Z := ks.mul kb
  obtain ⟨ak,bk,ek,hk⟩ := flatGeometry.coefficients
  have f7 : Known (flat Point) F7 := (((kc 4).mul y).add (ak.mul x)).add (x.pow 2)
  have r0 := ((hk.mul x).add (bk.mul z)).add ((bk.mul (x.pow 2)).mul (kc (1/4)))
  have r1 := (r0.sub ((kc 4).mul (y.pow 2))).add (((kc 8).mul y).mul z)
  have r : Known (flat Point) res :=
    ((r1.sub (((kc 12).mul x).mul y)).sub (x.pow 3)).replace (fun p => by simp only [res]; ring)
  exact ⟨f7,(ek.mul f7).sub r⟩

theorem ellControl {c : Cost Point} (g : Geometry c) : Known c ell :=
  ((Known.const c 2).mul g.qq).mul (g.tt.pow 2)

theorem denomControl {c : Cost Point} (g : Geometry c) (n : ℕ) :
    Known c (fun p => p.f^n * p.ell^2) := (g.ff.pow n).mul ((ellControl g).pow 2)

theorem denomFloor (n : ℕ) (p : Point) : 1/1000 ≤ p.f^n*p.ell^2 := by
  have hf : 1 ≤ p.f := by linarith [p.hf.1]
  have h := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 4/125) (by linarith [uniformEll p])).mpr (uniformEll p)
  have k := mul_le_mul (one_le_pow₀ (n := n) hf) h (by norm_num) (pow_nonneg p.fp.le _)
  linarith

theorem measuredCorrections : Known evenCost F7 ∧ Known evenCost F8 := by
  have flat7 := (reference7 flatGeometry).add
    ((denomControl flatGeometry 12).mul flatCorrections.1)
  have flat8 := (reference8 flatGeometry).add
    ((denomControl flatGeometry 14).mul flatCorrections.2)
  have id7 (p : Point) : rawEven p 5 / p.mass =
      realMoment (withoutInsertions p) 14 / p.mass + p.f^12*p.ell^2*p.F7 := by
    have e := (normalizedEven p).1
    rw [div_eq_iff (show p.f^12*p.ell^2 ≠ 0 by linarith [denomFloor 12 p]),sub_div] at e
    change realMoment p 14 / p.mass = _
    linarith
  have id8 (p : Point) : rawEven p 6 / p.mass =
      realMoment (withoutInsertions p) 16 / p.mass + p.f^14*p.ell^2*p.F8 := by
    have e := (normalizedEven p).2
    rw [div_eq_iff (show p.f^14*p.ell^2 ≠ 0 by linarith [denomFloor 14 p]),sub_div] at e
    change realMoment p 16 / p.mass = _
    linarith
  have n7 := boundedNormalize 5 (flat7.replace (fun p => (id7 p).symm)).bound
  have n8 := boundedNormalize 6 (flat8.replace (fun p => (id8 p).symm)).bound
  have g := measuredGeometry false
  refine ⟨((n7.sub (reference7 g)).div (denomControl g 12) (by norm_num)
    (denomFloor 12)).replace ?_, ((n8.sub (reference8 g)).div (denomControl g 14)
    (by norm_num) (denomFloor 14)).replace ?_⟩
  · intro p
    change ((realMoment p 14/p.mass) - realMoment (withoutInsertions p) 14/p.mass) /
      (p.f^12*p.ell^2) = p.F7
    rw [← sub_div]
    exact (normalizedEven p).1
  · intro p
    change ((realMoment p 16/p.mass) - realMoment (withoutInsertions p) 16/p.mass) /
      (p.f^14*p.ell^2) = p.F8
    rw [← sub_div]
    exact (normalizedEven p).2

def outputGap (p z : Point) :=
  diff f p z + diff m p z + diff q p z + diff r p z + diff t p z + joint p z

theorem evenStability : ∃ K : ℝ, 0 ≤ K ∧
    ∀ p z, outputGap p z ≤ K * (rawGap p z / (portal p z)^2) := by
  let g := measuredGeometry false
  have c := g.evenReadout measuredCorrections.1 measuredCorrections.2
  exact ((((g.ff.change.add g.mm.change).add g.qq.change).add g.rr.change).add g.tt.change).add c

end
end GHUX.Probe
