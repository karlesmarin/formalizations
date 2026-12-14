/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.BoundaryChoice

/-!
# Explicit rotation of two singular values

If r and s are positive, the modulus of a lies between them and |ab| = rs, two planar unitaries
are constructed that take the diagonal (r,s) to a triangular block with complex diagonal (a,b).
The case of equal endpoints is also included.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

open scoped ComplexOrder

structure Plane where
  p : ℂ
  q : ℂ
  u : ℂ
  v : ℂ
  first : p*conj p + q*conj q = 1
  second : u*conj u + v*conj v = 1
  cross : p*conj u + q*conj v = 0

namespace Plane

theorem flip (D : Plane) : D.u*conj D.p + D.v*conj D.q = 0 := by
  simpa [mul_comm] using congrArg (conj : ℂ → ℂ) D.cross

end Plane

private theorem unit_circle {r s t : ℝ} (hm : s ≤ t ∧ t ≤ r ∨ r ≤ t ∧ t ≤ s) :
    ∃ c d : ℝ, c^2 + d^2 = 1 ∧ r*c^2+s*d^2 = t := by
  have hp : ∃ f : ℝ, 0 ≤ f ∧ f ≤ 1 ∧ (r-s)*f = t-s := by
    rcases lt_trichotomy r s with h|h|h
    · refine ⟨(t-s)/(r-s),?_,?_,?_⟩
      · exact div_nonneg_of_nonpos (by rcases hm with hs|hs <;> linarith) (by linarith)
      · rw [div_le_iff_of_neg (by linarith : r-s < 0)]
        rcases hm with hs|hs <;> linarith
      · exact mul_div_cancel₀ _ (by linarith)
    · refine ⟨0,le_rfl,zero_le_one,?_⟩
      rcases hm with hs|hs <;> linarith
    · refine ⟨(t-s)/(r-s),?_,?_,?_⟩
      · exact div_nonneg (by rcases hm with hs|hs <;> linarith) (by linarith)
      · rw [div_le_iff₀ (by linarith : 0 < r-s)]
        rcases hm with hs|hs <;> linarith
      · exact mul_div_cancel₀ _ (by linarith)
  obtain ⟨f,hf,hg,he⟩ := hp
  refine ⟨Real.sqrt f,Real.sqrt (1-f),?_⟩
  rw [Real.sq_sqrt hf,Real.sq_sqrt (sub_nonneg.mpr hg)]
  constructor <;> linarith

theorem square_abs (z : ℂ) : ((‖z‖^2 : ℝ):ℂ) = z * conj z := by
  rw [← Complex.normSq_eq_norm_sq,Complex.mul_conj]

variable {r s : ℝ} {a b : ℂ}

theorem plane_pair (hr : 0 < r) (hs : 0 < s) (ha : a ≠ 0)
    (hm : s^2 ≤ ‖a‖^2 ∧ ‖a‖^2 ≤ r^2 ∨ r^2 ≤ ‖a‖^2 ∧ ‖a‖^2 ≤ s^2)
    (hp : ‖a‖^2 * ‖b‖^2 = r^2 * s^2) :
    ∃ P Q : Plane,
      P.p*r*Q.p + P.q*s*Q.u = a ∧ P.u*r*Q.p + P.v*s*Q.u = 0 ∧
      P.u*r*Q.q + P.v*s*Q.v = b := by
  obtain ⟨c,d,hc,hd⟩ := unit_circle hm
  have hc' : (c:ℂ)^2+(d:ℂ)^2 = 1 := by exact_mod_cast hc
  have hd' : (r:ℂ)^2*c^2+(s:ℂ)^2*d^2 = a*conj a := by
    rw [← square_abs]
    exact_mod_cast hd
  have hp' : (a*conj a)*(b*conj b) = (r:ℂ)^2*(s:ℂ)^2 := by
    rw [← square_abs,← square_abs]
    exact_mod_cast hp
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have ha' : conj a ≠ 0 := by simpa using ha
  have h1 : (r*c/conj a : ℂ)*conj (r*c/conj a : ℂ) +
      (s*d/conj a : ℂ)*conj (s*d/conj a : ℂ) = 1 := by
    simp only [map_div₀,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    field_simp
    linear_combination hd'
  have h2 : (-d*b/r : ℂ)*conj (-d*b/r : ℂ) + (c*b/s : ℂ)*conj (c*b/s : ℂ) = 1 := by
    simp only [map_div₀,map_mul,map_neg,Complex.conj_ofReal]
    field_simp
    linear_combination (b*conj b)*hd' + hp'
  have h3 : (r*c/conj a : ℂ)*conj (-d*b/r : ℂ) +
      (s*d/conj a : ℂ)*conj (c*b/s : ℂ) = 0 := by
    simp only [map_div₀,map_mul,map_neg,Complex.conj_ofReal]
    field_simp
    ring
  have h4 : (c:ℂ)*conj (c:ℂ) + (-(d:ℂ))*conj (-(d:ℂ)) = 1 := by
    simp only [map_neg,Complex.conj_ofReal,neg_mul_neg]
    simpa [sq] using hc'
  have h5 : (d:ℂ)*conj (d:ℂ) + (c:ℂ)*conj (c:ℂ) = 1 := by
    simpa [add_comm,sq] using hc'
  have h6 : (c:ℂ)*conj (d:ℂ) + (-(d:ℂ))*conj (c:ℂ) = 0 := by
    simp only [Complex.conj_ofReal]
    ring
  refine ⟨⟨_,_,_,_,h1,h2,h3⟩,⟨_,_,_,_,h4,h5,h6⟩,?_,?_,?_⟩
  · dsimp only
    field_simp
    linear_combination hd'
  · dsimp only
    field_simp
    ring
  · dsimp only
    field_simp
    linear_combination b*hc'

end GHUX.Boundary
