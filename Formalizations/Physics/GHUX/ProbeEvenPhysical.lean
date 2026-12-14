/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeOddPhysical

/-!
# Even corrections with and without the Majorana sources

The even moments of the matrix without insertions are subtracted from those of the physical
matrix. The three identities of the model are proved with the same coefficients that appear in the
estimate of the secants.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Matrix RingMatrix Point

def withoutInsertions (p : Point) : Point :=
  {p with a := 0, b := 0, ha := by norm_num, hb := by norm_num}

def changeMoment (p : Point) (j : ℕ) :=
  (physicalMatrix p ^ j) (Sum.inl 0) (Sum.inl 0) -
    (physicalMatrix (withoutInsertions p) ^ j) (Sum.inl 0) (Sum.inl 0)

set_option maxHeartbeats 2600000 in
theorem evenTwelve (p : Point) :
    changeMoment p 12 = ((p.f^12*(pathScale p)^2*p.X : ℝ) : ℂ) := by
  unfold changeMoment
  simp only [show (12 : ℕ) = 6+6 by decide, powerPair, activeRow6]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  simp [row6,withoutInsertions,pathScale,X]
  ring

set_option maxHeartbeats 3500000 in
theorem evenFourteen (p : Point) :
    changeMoment p 14 = ((p.f^14*(pathScale p)^2*p.F7 : ℝ) : ℂ) := by
  unfold changeMoment
  simp only [show (14 : ℕ) = 7+7 by decide, powerPair, activeRow7]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  simp [row7,withoutInsertions,pathScale,F7,A,X,Y,s]
  have h : (p.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.qp.ne'
  field_simp
  ring

set_option maxHeartbeats 6000000 in
theorem evenSixteen (p : Point) :
    changeMoment p 16 = ((p.f^16*(pathScale p)^2*p.F8 : ℝ) : ℂ) := by
  unfold changeMoment
  simp only [show (16 : ℕ) = 8+8 by decide, powerPair, activeRow8]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  simp [row8,withoutInsertions,pathScale,F8,res,F7,core,tailH,Point.E,A,B,X,Y,Z,s]
  have h : (p.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.qp.ne'
  field_simp
  ring

end
end GHUX.Probe
