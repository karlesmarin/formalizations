/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldRead

/-!
# Three variable positions in the seventh row

From the sixth row the matrix without insertions is subtracted. Only the three coordinates that
can vary and the reference value that enters the cross term are computed.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold
open GHUX.Probe GHUX.Probe.Point GHUX.RingMatrix Matrix
noncomputable section

def base (p : Point) : Point :=
  {p with a := 0, b := 0, ha := by norm_num, hb := by norm_num}

def row (p : Point) (k : ℕ) (i : Site) : ℂ :=
  (physicalMatrix p ^ k) (Sum.inl 0) i

def scale (p : Point) : ℝ := 2*p.m*p.q*p.t^2

def diff7 (p : Point) : Site → ℂ
  | .inl 3 => (p.f:ℂ)^7 * (scale p : ℂ) * (-p.b) * p.t
  | .inl 4 => (p.f:ℂ)^7 * (scale p : ℂ) * 2 * (p.a+p.b)
  | .inr 3 => (p.f:ℂ)^7 * (scale p : ℂ) * p.b^2
  | _ => 0

theorem row6base (p : Point) (i : Site) :
    row p 6 i = row (base p) 6 i +
      if i = Sum.inr 3 then (p.f:ℂ)^6 * scale p * p.b else 0 := by
  unfold row
  simp only [activeRow6]
  rcases i with i|i
  all_goals fin_cases i <;> simp [row6, base, scale]
  ring

theorem rowstep (p : Point) (j : Site) :
    row p 7 j = ∑ i, row6 p i * physicalMatrix p i j := by
  unfold row
  rw [pow_succ _ 6, Matrix.mul_apply]
  simp_rw [activeRow6]

set_option maxHeartbeats 2400000 in
theorem row7base (p : Point) (i : Site) :
    row p 7 i = row (base p) 7 i + diff7 p i := by
  rw [rowstep, rowstep]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_succ, Finset.univ_eq_empty,Finset.sum_empty]
  rcases i with i|i
  all_goals fin_cases i <;>
    simp [physicalMatrix,model,GHUX.Propagator.mass,coupling,bond,GHUX.Sparse.value,rsite,
      RingMatrix.p,row6,base,diff7,scale] <;> ring

theorem base63 (p : Point) : row (base p) 6 (Sum.inr 3) = 0 := by
  unfold row
  simp [activeRow6,row6,base]

theorem base7left (p : Point) (i : Fin 7) :
    row (base p) 7 (Sum.inl i) = 0 := by
  rw [rowstep]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  simp [physicalMatrix,model,GHUX.Propagator.mass, Matrix.diagonal_apply,RingMatrix.p,row6,base]

theorem base73 (p : Point) :
    row (base p) 7 (Sum.inr 3) = ((p.f^7 * scale p *
      (p.m^2+p.q^2+2*p.t^2+193/16+p.r/(2*p.q)) : ℝ) : ℂ) := by
  rw [rowstep]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  simp [physicalMatrix,model,GHUX.Propagator.mass,coupling,bond,GHUX.Sparse.value,rsite,
      row6,base,scale]
  have h : (p.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.qp.ne'
  field_simp
  ring

end
end GHUX.Fold
