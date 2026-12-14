/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PlaneOrder

/-!
# Multiplicative converse in order three

The triangular matrix with prescribed diagonal is constructed by two rotations. The extreme bounds
of the moduli of the eigenvalues and the equality of products are required. This step does not
presuppose that the eigenvalues are distinct nor does it promise diagonalizability if they repeat.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

open scoped ComplexOrder

variable {r s t : ℝ} {a b c : ℂ}

private theorem next_length (hr : 0 < r) (hs : 0 < s) (ha : a ≠ 0)
    (hp : ‖a‖^2 * ‖b‖^2 * ‖c‖^2 = r^2*s^2*t^2) :
    ∃ d : ℝ, 0 < d ∧ ‖a‖^2 * ‖(d:ℂ)‖^2 = r^2*s^2 ∧
      ‖b‖^2 * ‖c‖^2 = d^2 * t^2 := by
  have hn := norm_pos_iff.mpr ha
  have he : ‖a‖^2 * (r*s/‖a‖)^2 = r^2*s^2 := by
    rw [div_pow,mul_pow]
    field_simp
  refine ⟨r*s/‖a‖,by positivity,?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact he
  · apply mul_left_cancel₀ (pow_ne_zero 2 hn.ne')
    rw [← mul_assoc,← mul_assoc,he,hp]

theorem triangle (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : t^2 ≤ ‖a‖^2 ∧ ‖a‖^2 ≤ r^2)
    (h2 : t^2 ≤ ‖b‖^2 ∧ ‖b‖^2 ≤ r^2)
    (h3 : t^2 ≤ ‖c‖^2 ∧ ‖c‖^2 ≤ r^2)
    (hp : ‖a‖^2 * ‖b‖^2 * ‖c‖^2 = r^2*s^2*t^2) :
    ∃ u v w, Form r s t (tri a b c u v w) := by
  rcases le_total (s^2) (‖a‖^2) with hi|hi
  · obtain ⟨d,hd,he,hf⟩ := next_length hr hs ha hp
    have hl : ‖b‖^2 ≤ d^2 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
      rw [← hf]
      exact mul_le_mul_of_nonneg_left h3.1 (sq_nonneg _)
    obtain ⟨z,hz⟩ := Form.start hr hs ha (Or.inl ⟨hi,h1.2⟩) he t
    exact hz.finish hd ht hb (Or.inl ⟨h2.1,hl⟩) hf
  · have hp' : ‖a‖^2 * ‖b‖^2 * ‖c‖^2 = s^2*t^2*r^2 := hp.trans (by ring)
    obtain ⟨d,hd,he,hf⟩ := next_length hs ht ha hp'
    have hl : d^2 ≤ ‖b‖^2 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
      rw [← hf]
      exact mul_le_mul_of_nonneg_left h3.2 (sq_nonneg _)
    obtain ⟨z,hz⟩ := Form.start hs ht ha (Or.inl ⟨h1.1,hi⟩) he r
    obtain ⟨u,v,w,hh⟩ := hz.finish hd hr hb (Or.inr ⟨hl,h2.2⟩) hf
    exact ⟨u,v,w,hh.reorder⟩

theorem repeated_triangle (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (ha : a ≠ 0) (h1 : t^2 ≤ ‖a‖^2 ∧ ‖a‖^2 ≤ r^2)
    (h2 : ‖a‖^2 = s^2) (hp : ‖a‖^2 * ‖b‖^2 = r^2*t^2) :
    ∃ z, Form r s t (tri a b a z 0 0) := by
  obtain ⟨z,hz⟩ := Form.start hr ht ha (Or.inl h1) hp s
  exact ⟨z,(hz.phase hs h2).permute⟩

end GHUX.Boundary
