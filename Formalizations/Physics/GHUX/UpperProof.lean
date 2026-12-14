/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.UpperFinal

/-!
# T7. Global bound of the inverse of the ordered masses

The seven constants are gathered in the max norm and ε₀ = 1 is taken. The conclusion includes the
pairs with equal masses and is exactly the statement of the requested upper bound.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion.Upper
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

theorem rate_coords (i : Fin 7) : Rate 3 (fun p => coords p i) := by
  fin_cases i
  · exact rate_f.up (by decide)
  · exact rate_t.up (by decide)
  · exact rate_q
  · exact rate_r
  · exact rate_N
  · exact rate_a
  · exact rate_b

theorem simultaneous :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : ℝ) (p q : Parameters), Pair e p q →
      ‖coords p - coords q‖ ≤ C * cost 3 e p q := by
  have h : ∀ i : Fin 7, ∃ C : ℝ, 0 < C ∧ ∀ (e : ℝ) (p q : Parameters), Pair e p q →
      |coords p i - coords q i| ≤ C * cost 3 e p q := fun i => (rate_coords i).diff
  choose C hc hC using h
  have hi (i : Fin 7) : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (f := C) (fun j _ => (hc j).le) (Finset.mem_univ i)
  have hc' := (hc 0).trans_le (hi 0)
  refine ⟨∑ j, C j,hc',fun e p q hp => ?_⟩
  have hn := hp.cost_nonneg 3
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc'.le hn)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact (hC i e p q hp).trans (mul_le_mul_of_nonneg_right (hi i) hn)

end
end GHUX.Condicion.Upper

namespace GHUX.Condicion
open GHUX.Spectral

theorem condicion_upper_proof :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ p q : Parameters, Box p → Box q → ε ≤ p.s → ε ≤ q.s →
        ‖coords p - coords q‖ ≤ C * (ε⁻¹) ^ 3 * ‖massVec p - massVec q‖ := by
  obtain ⟨C,hC,h⟩ := Upper.simultaneous
  refine ⟨1,by norm_num,C,hC,fun ε he h1 p q hp hq he₁ he₂ => ?_⟩
  rw [mul_assoc]
  exact h ε p q ⟨he,h1,hp,hq,he₁,he₂⟩

end GHUX.Condicion
