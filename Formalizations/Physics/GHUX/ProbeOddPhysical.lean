/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeWalks78

/-!
# The odd moments eleven and thirteen

The odd moments that determine the two insertions are obtained directly. The identity is proved
before dividing by the scale and by the square of the first path to the source.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Matrix RingMatrix Point

def pathScale (p : Point) := 2*p.m*p.q*p.t^2

def nextRatio (p : Point) := p.m^2+p.q^2+2*p.t^2+193/16+p.r/(2*p.q)

theorem powerPair (p : Point) (j k : ℕ) :
    (physicalMatrix p ^ (j+k)) (Sum.inl 0) (Sum.inl 0) =
    ∑ i, (physicalMatrix p ^ j) (Sum.inl 0) i * (physicalMatrix p ^ k) (Sum.inl 0) i := by
  rw [pow_add, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  have e : (physicalMatrix p ^ k)ᵀ = physicalMatrix p ^ k := by rw [Matrix.transpose_pow,physSymmetric]
  rw [show (physicalMatrix p ^ k) i (Sum.inl 0) = (physicalMatrix p ^ k) (Sum.inl 0) i
    from congrFun (congrFun e (Sum.inl 0)) i]

set_option maxHeartbeats 2400000 in
theorem oddEleven (p : Point) :
    (physicalMatrix p ^ 11) (Sum.inl 0) (Sum.inl 0) =
      ((p.f^11*(pathScale p)^2*p.b : ℝ) : ℂ) := by
  rw [show physicalMatrix p ^ 11 = physicalMatrix p ^ (5+6) by rfl, powerPair]
  simp_rw [activeRow5,activeRow6]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  simp [row5,row6,pathScale]
  ring

set_option maxHeartbeats 2600000 in
theorem oddThirteen (p : Point) :
    (physicalMatrix p ^ 13) (Sum.inl 0) (Sum.inl 0) =
      ((p.f^13*(pathScale p)^2*signed13 nextRatio p : ℝ) : ℂ) := by
  rw [show physicalMatrix p ^ 13 = physicalMatrix p ^ (6+7) by rfl, powerPair]
  simp_rw [activeRow6,activeRow7]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  simp [row6,row7,pathScale,signed13,nextRatio]
  have h : (p.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.qp.ne'
  field_simp
  ring

end
end GHUX.Probe
