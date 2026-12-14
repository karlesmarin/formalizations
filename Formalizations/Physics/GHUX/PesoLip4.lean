/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoLip3

/-!
# `th:peso` (2), global Lipschitz inverse with insertions: assembly (GHU X, T8)

`KI`, the image of the box in coordinates `(f,t,q,r,m²,α,β)`, is compact; `psiR` is injective
on `KI` (`th_peso_2_inj_proof`) with injective differential (`fderiv_psi_inj`):
`GHUX.General.exists_inverse_lipschitz` gives the constant, and `psiR (coordIns p)` is
`(Z_a, S₁,…,S₉)`, exactly the data of `dataDist2`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters (Za powerSum coordDistIns coordDist dataDist2 SameCoordIns SameCoord)

noncomputable section

/-- Image of the box in coordinates `(f,t,q,r,m²,α,β)`. -/
def KI : Set (Fin 7 → ℝ) := {x | ∃ p : Parameters, Box p ∧ coordIns p = x}

theorem KI_compact : IsCompact KI := by
  let S : Set (Fin 7 → ℝ) := Set.pi Set.univ (fun i => Set.Icc
    (![(500:ℝ), 2/5, 1/10, 1/5, 0, 0, 0] i) (![(5000:ℝ), 6/5, 2/5, 1/2, 1/25, 1/5000, 1/100000] i))
  have hS : IsCompact S := isCompact_univ_pi (fun i => isCompact_Icc)
  let g : (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun y => ![y 0, y 1, y 2, y 3, y 4 ^ 2, y 5, y 6]
  have hg : Continuous g := by
    refine continuous_pi (fun i => ?_)
    fin_cases i <;> simp [g] <;> fun_prop
  have himg : KI = g '' S := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨![p.f, p.t, p.q, p.r, p.m, p.a, p.b], ?_, ?_⟩
      · intro i _
        fin_cases i
        · exact hp.f
        · exact hp.t
        · exact hp.q
        · exact hp.r
        · exact hp.m
        · exact hp.a
        · exact hp.b
      · simp [g, coordIns]
    · rintro ⟨y, hy, rfl⟩
      have h0 := hy 0 (Set.mem_univ _)
      have h1 := hy 1 (Set.mem_univ _)
      have h2 := hy 2 (Set.mem_univ _)
      have h3 := hy 3 (Set.mem_univ _)
      have h4 := hy 4 (Set.mem_univ _)
      have h5 := hy 5 (Set.mem_univ _)
      have h6 := hy 6 (Set.mem_univ _)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Set.mem_Icc]
        at h0 h1 h2 h3 h4 h5 h6
      refine ⟨⟨y 0, y 1, y 2, y 3, y 4, y 5, y 6⟩, ⟨h0, h1, h2, h3, h4, h5, h6⟩, ?_⟩
      simp [g, coordIns]
  rw [himg]
  exact hS.image hg

theorem psi_injOn : Set.InjOn (psiR (R := ℝ) : (Fin 7 → ℝ) → Fin 10 → ℝ) KI := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
  have hj := fun j => congrFun h j
  simp only [psi_real] at hj
  have hZ : p.Za = q.Za := by simpa using hj 0
  have hS : ∀ k ∈ Finset.Icc 1 9, powerSum p k = powerSum q k := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have := hj ⟨k, by omega⟩
    simpa [show k ≠ 0 by omega] using this
  have := th_peso_2_inj_proof p q hp hq hZ hS
  obtain ⟨⟨hf, ht, hq', hr, hm⟩, ha, hb⟩ := this
  funext i
  fin_cases i <;> simp [coordIns, hf, ht, hq', hr, hm, ha, hb]

theorem psi_inverse_lipschitz :
    ∃ C : ℝ, ∀ x ∈ KI, ∀ y ∈ KI, ‖x - y‖ ≤ C * ‖psiR x - psiR y‖ := by
  refine GHUX.General.exists_inverse_lipschitz (f := (psiR (R := ℝ) : (Fin 7 → ℝ) → Fin 10 → ℝ))
    (f' := fun x => fderiv ℝ (psiR (R := ℝ) : (Fin 7 → ℝ) → Fin 10 → ℝ) x) KI_compact ?_ ?_
    psi_injOn
  · intro x _
    exact psi_contDiff.hasStrictFDerivAt one_ne_zero
  · rintro _ ⟨p, hp, rfl⟩
    exact fderiv_psi_inj p hp

/-- `th:peso`, claim 2, global Lipschitz inverse with uniform constant. -/
theorem th_peso_2_lip_proof :
    ∃ L : ℝ, 0 < L ∧ ∀ p q : Parameters, Box p → Box q →
      coordDistIns p q ≤ L * dataDist2 p q := by
  obtain ⟨C, hC⟩ := psi_inverse_lipschitz
  refine ⟨7 * (|C| + 1), by positivity, ?_⟩
  intro p q hp hq
  have hx : coordIns p ∈ KI := ⟨p, hp, rfl⟩
  have hy : coordIns q ∈ KI := ⟨q, hq, rfl⟩
  have hlip := hC _ hx _ hy
  -- the data
  have hD0 : 0 ≤ ∑ k ∈ Finset.Icc 1 9, |powerSum p k - powerSum q k| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdd : 0 ≤ dataDist2 p q := by
    unfold dataDist2
    positivity
  have hpsi : ‖psiR (coordIns p) - psiR (coordIns q)‖ ≤ dataDist2 p q := by
    rw [pi_norm_le_iff_of_nonneg hdd]
    intro j
    rw [Pi.sub_apply, psi_real, psi_real, Real.norm_eq_abs]
    by_cases hj : (j : ℕ) = 0
    · simp only [hj, ite_true]
      unfold dataDist2
      linarith
    · simp only [hj, ite_false]
      have hk : (j : ℕ) ∈ Finset.Icc 1 9 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have := Finset.single_le_sum (f := fun k => |powerSum p k - powerSum q k|)
        (fun _ _ => abs_nonneg _) hk
      unfold dataDist2
      have h2 := abs_nonneg (p.Za - q.Za)
      linarith
  have hcd : coordDistIns p q ≤ 7 * ‖coordIns p - coordIns q‖ := by
    unfold coordDistIns coordDist
    have k0 : |p.f - q.f| ≤ ‖coordIns p - coordIns q‖ := by
      simpa [coordIns] using norm_le_pi_norm (coordIns p - coordIns q) 0
    have k1 : |p.t - q.t| ≤ ‖coordIns p - coordIns q‖ := by
      simpa [coordIns] using norm_le_pi_norm (coordIns p - coordIns q) 1
    have k2 : |p.q - q.q| ≤ ‖coordIns p - coordIns q‖ := by
      simpa [coordIns] using norm_le_pi_norm (coordIns p - coordIns q) 2
    have k3 : |p.r - q.r| ≤ ‖coordIns p - coordIns q‖ := by
      simpa [coordIns] using norm_le_pi_norm (coordIns p - coordIns q) 3
    have k4 : |p.m ^ 2 - q.m ^ 2| ≤ ‖coordIns p - coordIns q‖ := by
      simpa [coordIns] using norm_le_pi_norm (coordIns p - coordIns q) 4
    have k5 : |p.a - q.a| ≤ ‖coordIns p - coordIns q‖ := by
      simpa [coordIns] using norm_le_pi_norm (coordIns p - coordIns q) 5
    have k6 : |p.b - q.b| ≤ ‖coordIns p - coordIns q‖ := by
      simpa [coordIns] using norm_le_pi_norm (coordIns p - coordIns q) 6
    linarith
  have hC1 : C * ‖psiR (coordIns p) - psiR (coordIns q)‖ ≤
      |C| * ‖psiR (coordIns p) - psiR (coordIns q)‖ :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
  have hC2 : |C| * ‖psiR (coordIns p) - psiR (coordIns q)‖ ≤ |C| * dataDist2 p q :=
    mul_le_mul_of_nonneg_left hpsi (abs_nonneg _)
  have hfin : 7 * (|C| + 1) * dataDist2 p q = 7 * (|C| * dataDist2 p q) + 7 * dataDist2 p q := by
    ring
  nlinarith

end

end GHUX.Spectral.Peso
