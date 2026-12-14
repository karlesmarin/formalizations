/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDual9

/-!
# `th:peso` (2), kernel of the differential: case `α = β = 0` (GHU X, T8)

The derivative of `phi` along a direction over the dual numbers kills, in the conservative case, the constant infinitesimal part; this is the step that links with the rank of the differential.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters (phi coord ConsBox)

noncomputable section

local notation "ι" => (TrivSqZeroExt.inl : ℝ → Dn)

theorem snd_phiR_const (x5 : Fin 5 → ℝ) (k : Fin 5) :
    (phiR (fun i => TrivSqZeroExt.inl (x5 i) : Fin 5 → Dn) k).snd = 0 := by
  have := map_phiR (TrivSqZeroExt.inlAlgHom ℝ ℝ ℝ) x5 k
  have h2 : phiR (fun i => TrivSqZeroExt.inl (x5 i) : Fin 5 → Dn) k =
      TrivSqZeroExt.inl (phiR x5 k) := by
    simpa using this.symm
  rw [h2]
  simp

theorem core_zero (p : Parameters) (hp : Box p) (hz : ¬ 0 < p.a + p.b) (w : Fin 7 → ℝ)
    (hw : ∀ j, (psiR (Epath (coordIns p) w) j).snd = 0) : w = 0 := by
  have ha0 : p.a = 0 := by
    have := hp.a.1
    have := hp.b.1
    have := not_lt.mp hz
    linarith
  have hb0 : p.b = 0 := by
    have := hp.a.1
    have := hp.b.1
    have := not_lt.mp hz
    linarith
  obtain ⟨hd, hZ⟩ := ker_data (coordIns p) w hw
  have e5 : Epath (coordIns p) w 5 = TrivSqZeroExt.inr (w 5) := by
    simp [Epath, coordIns, ha0]
  have e6 : Epath (coordIns p) w 6 = TrivSqZeroExt.inr (w 6) := by
    simp [Epath, coordIns, hb0]
  have c5 : Cst (coordIns p) 5 = 0 := by simp [Cst, coordIns, ha0]
  have c6 : Cst (coordIns p) 6 = 0 := by simp [Cst, coordIns, hb0]
  have hab : Epath (coordIns p) w 5 * Epath (coordIns p) w 6 = 0 := by
    rw [e5, e6]
    ext <;> simp
  have hfu : ϖ (Epath (coordIns p) w 0) ≠ 0 := by
    simp only [Epath, coordIns, ϖ_apply]
    simpa using hp.fpos.ne'
  -- α' + β' = 0
  have hsig : Epath (coordIns p) w 5 + Epath (coordIns p) w 6 = 0 := by
    have d1 := hd 1 (by norm_num) (by norm_num)
    rw [read1R, read1R, c5, c6] at d1
    apply cancel hfu
    linear_combination -d1
  -- part of `phi`
  have hdiff : Differentiable ℝ (phiR (R := ℝ)) := by
    rw [phiR_real]
    exact phi_diff
  let x5 : Fin 5 → ℝ := ![p.f, p.t, p.q, p.r, p.m ^ 2]
  let w5 : Fin 5 → ℝ := ![w 0, w 1, w 2, w 3, w 4]
  let E5 : Fin 5 → Dn := fun i => TrivSqZeroExt.inl (x5 i) + TrivSqZeroExt.inr (w5 i)
  let C5 : Fin 5 → Dn := fun i => TrivSqZeroExt.inl (x5 i)
  have hlink := fun k => fderiv_eq_snd (n := 5) (m := 5) (fun R _ _ => phiR)
    (fun R R' _ _ _ _ φ x j => map_phiR φ x j) hdiff x5 w5 k
  have hCC : Cst (coordIns p) 5 * Cst (coordIns p) 6 = 0 := by rw [c5, c6]; simp
  have hsnd : ∀ k : Fin 5, (phiR E5 k).snd = 0 := by
    intro k
    fin_cases k
    · show (phiR E5 0).snd = 0
      have h0 : phiR E5 0 = phiR C5 0 := hZ
      rw [h0]
      exact snd_phiR_const x5 0
    · show (phiR E5 1).snd = 0
      have e := dd_even2 E5 (Epath (coordIns p) w 5) (Epath (coordIns p) w 6) hab
      have f := dd_even2 C5 (Cst (coordIns p) 5) (Cst (coordIns p) 6) hCC
      have h2 := hd 2 (by norm_num) (by norm_num)
      have : phiR E5 1 = phiR C5 1 := by rw [← e, ← f]; exact h2
      rw [this]
      exact snd_phiR_const x5 1
    · show (phiR E5 2).snd = 0
      have e := dd_even4 E5 (Epath (coordIns p) w 5) (Epath (coordIns p) w 6) hab
      have f := dd_even4 C5 (Cst (coordIns p) 5) (Cst (coordIns p) 6) hCC
      have h2 := hd 4 (by norm_num) (by norm_num)
      have : phiR E5 2 = phiR C5 2 := by rw [← e, ← f]; exact h2
      rw [this]
      exact snd_phiR_const x5 2
    · show (phiR E5 3).snd = 0
      have e := dd_even6 E5 (Epath (coordIns p) w 5) (Epath (coordIns p) w 6) hab
      have f := dd_even6 C5 (Cst (coordIns p) 5) (Cst (coordIns p) 6) hCC
      have h2 := hd 6 (by norm_num) (by norm_num)
      have : phiR E5 3 = phiR C5 3 := by rw [← e, ← f]; exact h2
      rw [this]
      exact snd_phiR_const x5 3
    · show (phiR E5 4).snd = 0
      have e := dd_even8 E5 (Epath (coordIns p) w 5) (Epath (coordIns p) w 6) hab
      have f := dd_even8 C5 (Cst (coordIns p) 5) (Cst (coordIns p) 6) hCC
      have h2 := hd 8 (by norm_num) (by norm_num)
      have : phiR E5 4 = phiR C5 4 := by rw [← e, ← f]; exact h2
      rw [this]
      exact snd_phiR_const x5 4
  have hfd : fderiv ℝ (phiR (R := ℝ)) x5 w5 = 0 := by
    funext k
    rw [hlink k]
    exact hsnd k
  rw [phiR_real] at hfd
  have hx5 : x5 ∈ ConsBox := ⟨p, hp, ⟨ha0, hb0⟩, rfl⟩
  have hw5 : w5 = 0 :=
    (injective_iff_map_eq_zero _).1 (fderiv_phi_inj x5 hx5) w5 hfd
  have h0 : w 0 = 0 := by simpa [w5] using congrFun hw5 0
  have h1 : w 1 = 0 := by simpa [w5] using congrFun hw5 1
  have h2 : w 2 = 0 := by simpa [w5] using congrFun hw5 2
  have h3 : w 3 = 0 := by simpa [w5] using congrFun hw5 3
  have h4 : w 4 = 0 := by simpa [w5] using congrFun hw5 4
  -- d₉
  have hsC : Cst (coordIns p) 5 + Cst (coordIns p) 6 = 0 := by rw [c5, c6]; simp
  have d9 := hd 9 (by norm_num) (by norm_num)
  rw [dd_nine _ _ _ _ _ _ _ hsig, dd_nine _ _ _ _ _ _ _ hsC, c6] at d9
  have hfE : ϖ (Epath (coordIns p) w 0) = p.f := by simp [Epath, coordIns, ϖ_apply]
  have htE : ϖ (Epath (coordIns p) w 1) = p.t := by simp [Epath, coordIns, ϖ_apply]
  have hqE : ϖ (Epath (coordIns p) w 2) = p.q := by simp [Epath, coordIns, ϖ_apply]
  have hu : ϖ (4 * Epath (coordIns p) w 0 ^ 9 * Epath (coordIns p) w 2 ^ 2 *
      (Epath (coordIns p) w 1 ^ 2) ^ 2) ≠ 0 := by
    simp only [map_mul, map_pow, map_ofNat, hfE, htE, hqE]
    have := hp.fpos
    have := hp.qpos
    have := hp.tpos
    positivity
  have hb : Epath (coordIns p) w 6 = 0 := by
    apply cancel hu
    linear_combination -d9
  have h6 : w 6 = 0 := by
    rw [e6] at hb
    simpa using congrArg TrivSqZeroExt.snd hb
  have h5 : w 5 = 0 := by
    rw [e5, e6] at hsig
    have := congrArg TrivSqZeroExt.snd hsig
    simp at this
    linarith
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6]

end

end GHUX.Spectral.Peso
