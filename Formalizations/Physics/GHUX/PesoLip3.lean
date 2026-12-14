/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDual10
public import Formalizations.Physics.GHUX.PesoThm2Closed
public import Formalizations.Physics.GHUX.InverseLipschitz

/-!
# `th:peso` (2), global Lipschitz inverse with insertions (GHU X, T8)

`psiR` (`Z_a, T₁,…,T₉`) is `C¹`, injective on the image `KI` of the box
(`th_peso_2_inj_proof`) and its differential is injective at every point of `KI`
(`core_of_ker` for `α+β > 0`, `core_zero` for `α = β = 0`); `exists_inverse_lipschitz` gives the
Lipschitz inverse and the data of the statement are exactly `psiR`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters (Za powerSum coordDistIns coordDist dataDist2 SameCoordIns SameCoord)

noncomputable section

theorem dd_contDiff (k : ℕ) : ContDiff ℝ 1 (fun x : Fin 7 → ℝ =>
    dd (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) k) := by
  by_cases hk : k ≤ 9
  · interval_cases k <;>
      simp [dd, dataR, rawR, cR, DR, FR, IR, AR, k16] <;> fun_prop
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 10 := ⟨k - 10, by omega⟩
    simp [dd, dataR, rawR]
    exact contDiff_const

theorem Tn_contDiff (k : ℕ) : ContDiff ℝ 1 (fun x : Fin 7 → ℝ =>
    TnR (dd (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)) k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have h : (fun x : Fin 7 → ℝ => TnR (dd (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)) 0) =
          fun _ => 0 := by
        funext x
        rw [TnR]
      rw [h]
      exact contDiff_const
    | succ n =>
      have h : (fun x : Fin 7 → ℝ => TnR (dd (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)) (n + 1)) =
          fun x => -((n : ℝ) + 1) * dd (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (n + 1)
            - ∑ i : Fin n, TnR (dd (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)) (i + 1) *
              dd (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (n - i) := by
        funext x
        rw [TnR]
      rw [h]
      exact (contDiff_const.mul (dd_contDiff (n + 1))).sub
        (ContDiff.sum fun i _ => (ih (i + 1) (by omega)).mul (dd_contDiff (n - i)))

theorem psi_contDiff : ContDiff ℝ 1 (psiR (R := ℝ) : (Fin 7 → ℝ) → Fin 10 → ℝ) := by
  rw [contDiff_pi]
  intro j
  by_cases hj : (j : ℕ) = 0
  · have : ∀ x : Fin 7 → ℝ, psiR x j = ZR (x 0) (x 2) := by
      intro x
      simp [psiR, hj]
    simp_rw [this]
    simp [ZR, k16]
    fun_prop
  · have : ∀ x : Fin 7 → ℝ, psiR x j =
        TnR (dd (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)) j := by
      intro x
      simp only [psiR, hj, ite_false]
      rfl
    simp_rw [this]
    exact Tn_contDiff j

theorem psi_real (p : Parameters) (j : Fin 10) :
    psiR (coordIns p) j = if (j : ℕ) = 0 then Za p else powerSum p j := by
  by_cases hj : (j : ℕ) = 0
  · simp only [psiR, hj, ite_true]
    simp [ZR, k16, Za, coordIns]
    norm_num
  · have h1 : 1 ≤ (j : ℕ) := by omega
    have h9 : (j : ℕ) ≤ 9 := by omega
    simp only [psiR, hj, ite_false]
    rw [powerSum_eq_Tn p j h1 h9]
    apply TnR_congr
    intro i hi1 hi9
    rw [dataR_real p i (by omega)]
    simp [coordIns]

theorem fderiv_psi_inj (p : Parameters) (hp : Box p) :
    Function.Injective (fderiv ℝ (psiR (R := ℝ) : (Fin 7 → ℝ) → Fin 10 → ℝ) (coordIns p)) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  intro w hw
  have hnat : ∀ (R R' : Type) [CommRing R] [Algebra ℝ R] [CommRing R'] [Algebra ℝ R']
      (φ : R →ₐ[ℝ] R') (x : Fin 7 → R) (j : Fin 10),
      φ (psiR x j) = psiR (fun i => φ (x i)) j := fun _ _ _ _ _ _ φ x j => map_psiR φ x j
  have hsnd : ∀ j, (psiR (Epath (coordIns p) w) j).snd = 0 := by
    intro j
    have := fderiv_eq_snd (n := 7) (m := 10) (fun R _ _ => psiR) hnat
      (psi_contDiff.differentiable one_ne_zero) (coordIns p) w j
    have h2 : (psiR (Epath (coordIns p) w) j).snd = (fderiv ℝ psiR (coordIns p) w) j :=
      this.symm
    rw [h2, hw]
    rfl
  by_cases hpos : 0 < p.a + p.b
  · exact core_of_ker p hp hpos w hsnd
  · exact core_zero p hp hpos w hsnd

end

end GHUX.Spectral.Peso
