/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ActivaStatement
public import Formalizations.Physics.GHUX.ProbeWalks56

/-!
# The three moments of the fold geometry

The fifth active moment is read from the quadratic norm of the fifth row of walks. The first four
moments are reused from the T11 computation.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold
open GHUX.Probe GHUX.Probe.Point GHUX.RingMatrix Matrix
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

def W₀ (q r v : ℝ) := (2*q+r/4)^2+q^2*v
def W₁ (q r v : ℝ) := (4+v)*W₀ q r v + r^2*(2*q+r/4)^2+4*v*q*(2*q+r/4)
def W₂ (q r v : ℝ) :=
  ((4+v+r^2)*(2*q+r/4)+2*q*v)^2 + v*(2*(2*q+r/4)+q*(4+v))^2 +
    (2*q*v)^2 + 4*v*(2*q+r/4)^2

def five (p : Point) : ℝ :=
  p.mass * ((p.g^2+p.W0)^2 + p.g^2*p.W0 + 2*p.g*p.W1 +
     p.H^4*W₂ p.q p.r (p.t^2))

theorem w0 (p : Point) : p.W0 = p.H^2 * W₀ p.q p.r (p.t^2) := by
  unfold W0 U angle W₀
  have h := p.qp.ne'
  field_simp

theorem w1 (p : Point) : p.W1 = p.H^3 * W₁ p.q p.r (p.t^2) := by
  unfold W1 V U angle W₁ W₀
  have h := p.qp.ne'
  field_simp

theorem squareSum (p : Point) (k : ℕ) :
    (physicalMatrix p ^ (k+k)) (Sum.inl 0) (Sum.inl 0) =
    ∑ i, (physicalMatrix p ^ k) (Sum.inl 0) i ^ 2 := by
  rw [pow_add, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  have e : (physicalMatrix p ^ k)ᵀ = physicalMatrix p ^ k := by
    rw [Matrix.transpose_pow,physSymmetric]
  rw [show (physicalMatrix p ^ k) i (Sum.inl 0) = (physicalMatrix p ^ k) (Sum.inl 0) i
    from congrFun (congrFun e (Sum.inl 0)) i, pow_two]

set_option maxHeartbeats 2300000 in
theorem tenth (p : Point) :
    (physicalMatrix p ^ 10) (Sum.inl 0) (Sum.inl 0) = (five p : ℂ) := by
  rw [show (10:ℕ) = 5+5 by rfl, squareSum]
  simp_rw [activeRow5]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_succ, Finset.univ_eq_empty,Finset.sum_empty]
  unfold five
  rw [w0,w1]
  simp [row5,Point.mass,Point.g,H,W₂,W₁,W₀]
  ring

def pt (p : Parameters) (h : GHUX.Activa.InteriorPos p) : Point :=
  ⟨p.f,p.t,p.q,p.r,p.m,p.a,p.b,by rcases h with ⟨h,i,_⟩; exact ⟨h.le,i.le⟩,
   by rcases h with ⟨_,_,h,i,_⟩; exact ⟨h.le,i.le⟩,
   by rcases h with ⟨_,_,_,_,h,i,_⟩; exact ⟨h.le,i.le⟩,
   by rcases h with ⟨_,_,_,_,_,_,h,i,_⟩; exact ⟨h.le,i.le⟩,
   by rcases h with ⟨_,_,_,_,_,_,_,_,h,i,_⟩; exact ⟨h,i.le⟩,
   by rcases h with ⟨_,_,_,_,_,_,_,_,_,_,h,i,_⟩; exact ⟨h.le,i.le⟩,
   by rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,i⟩; exact ⟨h.le,i.le⟩⟩

theorem read (p : Parameters) (h : GHUX.Activa.InteriorPos p) (k : ℕ) :
    p.activeMoment k =
    ((physicalMatrix (pt p h) ^ (2*k)) (Sum.inl 0) (Sum.inl 0)).re := by
  unfold activeMoment
  rw [← pow_mul]
  rfl

end
end GHUX.Fold
