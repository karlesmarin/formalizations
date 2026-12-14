/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldTail

/-!
# Dependence of the sixth and seventh moments on the insertions

Computes two differences of moments by means of the sum of squares of the rows. Keeps the reading
without insertions as an entry of the power of the matrix.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold
open GHUX.Probe GHUX.Probe.Point GHUX.RingMatrix Matrix
open GHUX.Spectral GHUX.Spectral.Parameters GHUX.Activa
noncomputable section

def slope (q r m t : ℝ) : ℝ := 2*(m^2+q^2) + 5*t^2 + 193/8 + r/q

theorem step6 (p : Point) :
    (physicalMatrix p ^ 12) (Sum.inl 0) (Sum.inl 0) -
    (physicalMatrix (base p) ^ 12) (Sum.inl 0) (Sum.inl 0) =
    ((p.f^12 * (scale p)^2 * p.b^2 : ℝ) : ℂ) := by
  rw [squareSum p 6, squareSum (base p) 6, ← Finset.sum_sub_distrib]
  change ∑ i, ((row p 6 i)^2 - (row (base p) 6 i)^2) = _
  simp_rw [row6base p]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  simp [base63]
  ring

theorem step7 (p : Point) :
    (physicalMatrix p ^ 14) (Sum.inl 0) (Sum.inl 0) -
    (physicalMatrix (base p) ^ 14) (Sum.inl 0) (Sum.inl 0) =
    ((p.f^14 * (scale p)^2 *
     (4*(p.a+p.b)^2 + slope p.q p.r p.m p.t * p.b^2 + p.b^4) : ℝ) : ℂ) := by
  rw [squareSum p 7, squareSum (base p) 7, ← Finset.sum_sub_distrib]
  change ∑ i, ((row p 7 i)^2 - (row (base p) 7 i)^2) = _
  simp_rw [row7base p]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  simp [diff7, base7left, base73, slope]
  have h : (p.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.qp.ne'
  field_simp
  ring

def clean (p : Parameters) : Parameters := { p with a := 0, b := 0 }
def factor (p : Parameters) (k : ℕ) := p.f^(2*k) * (2*p.m*p.q*p.t^2)^2
def last (p : Parameters) :=
  4*(p.a+p.b)^2 + slope p.q p.r p.m p.t * p.b^2 + p.b^4

theorem readClean (p : Parameters) (h : InteriorPos p) (k : ℕ) :
    (clean p).activeMoment k =
    ((physicalMatrix (base (pt p h)) ^ (2*k)) (Sum.inl 0) (Sum.inl 0)).re := by
  unfold activeMoment
  rw [← pow_mul]
  rfl

theorem sixth (p : Parameters) (h : InteriorPos p) :
    p.activeMoment 6 = (clean p).activeMoment 6 + factor p 6 * p.b^2 := by
  rw [read p h,readClean p h]
  have e := congrArg Complex.re (step6 (pt p h))
  rw [Complex.sub_re,Complex.ofReal_re] at e
  exact sub_eq_iff_eq_add'.mp e

theorem seventh (p : Parameters) (h : InteriorPos p) :
    p.activeMoment 7 = (clean p).activeMoment 7 + factor p 7 * last p := by
  rw [read p h,readClean p h]
  have e := congrArg Complex.re (step7 (pt p h))
  rw [Complex.sub_re,Complex.ofReal_re] at e
  exact sub_eq_iff_eq_add'.mp e

end
end GHUX.Fold
