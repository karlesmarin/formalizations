/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoThm1

/-!
# `th:peso` (1), minimality of the first prefix, conditional on the domain bridge (GHU X, T8)

`th_peso_1_min_of_dominio`: under the literal premise of `GHUX.Dominio.exists_ne_eq_of_five_four`
(invariance of domain: four continuous data on a nonempty open set of `ℝ⁵` confuse two distinct
points), with `m > 0`, `Z_a` and the first three sums do not suffice. The bridge is proved
in another chain (TauCeti); here it is a hypothesis.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters (phi coord Za sqSum powerSum Conservative SameCoord phi_coord)

theorem phi_continuous : Continuous phi := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [phi] <;> fun_prop

theorem th_peso_1_min_of_dominio
    (h : ∀ U : Set (Fin 5 → ℝ), IsOpen U → U.Nonempty → ∀ g : (Fin 5 → ℝ) → (Fin 4 → ℝ),
      ContinuousOn g U → ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ g x = g y) :
    ∃ p q : Parameters, Box p ∧ Box q ∧ Conservative p ∧ Conservative q ∧ 0 < p.m ∧ 0 < q.m ∧
      p.Za = q.Za ∧ (∀ k ∈ Finset.Icc 1 3, sqSum p k = sqSum q k) ∧ ¬ SameCoord p q := by
  let U : Set (Fin 5 → ℝ) :=
    ((fun x => x 0) ⁻¹' Set.Ioo (500:ℝ) 5000) ∩ ((fun x => x 1) ⁻¹' Set.Ioo (2/5:ℝ) (6/5)) ∩
    ((fun x => x 2) ⁻¹' Set.Ioo (1/10:ℝ) (2/5)) ∩ ((fun x => x 3) ⁻¹' Set.Ioo (1/5:ℝ) (1/2)) ∩
    ((fun x => x 4) ⁻¹' Set.Ioo (0:ℝ) (1/625))
  have hU : IsOpen U := by
    refine IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter ?_ ?_) ?_) ?_) ?_ <;>
      exact isOpen_Ioo.preimage (continuous_apply _)
  have hne : U.Nonempty := ⟨![1000, 1, 3/10, 2/5, 1/1000], by
    simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    norm_num⟩
  let g : (Fin 5 → ℝ) → (Fin 4 → ℝ) := fun x => ![phi x 0, phi x 1, phi x 2, phi x 3]
  have hg : ContinuousOn g U := by
    apply Continuous.continuousOn
    refine continuous_pi fun i => ?_
    have hphik : ∀ k, Continuous fun x => phi x k := fun k => (continuous_apply k).comp phi_continuous
    fin_cases i <;> simp [g, hphik]
  obtain ⟨x, hx, y, hy, hxy, hgxy⟩ := h U hU hne g hg
  -- parameter point associated to `x ∈ U`
  have mk : ∀ z ∈ U, ∃ p : Parameters, Box p ∧ Conservative p ∧ 0 < p.m ∧ coord p = z := by
    intro z hz
    simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo] at hz
    obtain ⟨⟨⟨⟨⟨f1, f2⟩, t1, t2⟩, q1, q2⟩, r1, r2⟩, n1, n2⟩ := hz
    have hm : 0 < Real.sqrt (z 4) := Real.sqrt_pos.mpr n1
    have hm2 : Real.sqrt (z 4) ^ 2 = z 4 := Real.sq_sqrt n1.le
    refine ⟨⟨z 0, z 1, z 2, z 3, Real.sqrt (z 4), 0, 0⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl⟩, hm, ?_⟩
    · exact ⟨f1.le, f2.le⟩
    · exact ⟨t1.le, t2.le⟩
    · exact ⟨q1.le, q2.le⟩
    · exact ⟨r1.le, r2.le⟩
    · refine ⟨hm.le, ?_⟩
      nlinarith [Real.sqrt_nonneg (z 4)]
    · exact ⟨le_refl _, by norm_num⟩
    · exact ⟨le_refl _, by norm_num⟩
    · funext i
      fin_cases i <;> simp [coord, hm2]
  obtain ⟨p, hp, cp, hpm, hpx⟩ := mk x hx
  obtain ⟨q, hq, cq, hqm, hqy⟩ := mk y hy
  have e0 := congrFun hgxy 0
  have e1 := congrFun hgxy 1
  have e2 := congrFun hgxy 2
  have e3 := congrFun hgxy 3
  simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3
  rw [← hpx, ← hqy, phi_coord p cp, phi_coord q cq] at e0 e1 e2 e3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3
  refine ⟨p, q, hp, hq, cp, cq, hpm, hqm, e0, ?_, ?_⟩
  · -- prefix of six data and traces
    have hpre : Parameters.Prefix p q 6 := by
      intro i hi
      interval_cases i
      · simp [Parameters.data, Parameters.raw, Parameters.center]
      · rw [data_odd_zero p cp 1 (by omega), data_odd_zero q cq 1 (by omega)]
      · exact e1
      · rw [data_odd_zero p cp 3 (by omega), data_odd_zero q cq 3 (by omega)]
      · exact e2
      · rw [data_odd_zero p cp 5 (by omega), data_odd_zero q cq 5 (by omega)]
      · exact e3
    have htr := (Parameters.traces_iff p q (by norm_num : 6 ≤ 13)).mpr hpre
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have := htr (2 * k - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    simp only [sqSum, powerSum, this]
  · intro hs
    apply hxy
    rw [← hpx, ← hqy]
    funext i
    obtain ⟨s0, s1, s2, s3, s4⟩ := hs
    fin_cases i <;> simp [coord, s0, s1, s2, s3, s4]

end GHUX.Spectral.Peso
