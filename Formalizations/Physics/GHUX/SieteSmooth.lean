/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteMain
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# `dataMap` is smooth (GHU X, T9, gap H4(b))

`dataMap` is polynomial in the seven parameters: `traceSum_P` plus `P1..P9` and `moment1..3`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters
open GHUX.Siete
noncomputable section

theorem cd_cc (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 9) :
    ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => (ofVec x).cc k) := by
  have h0 : ∀ i : Fin 7, ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => x i) := fun i => by fun_prop
  obtain ⟨h1, h2⟩ := hk
  interval_cases k <;>
  · simp only [cc, raw, center, A, h, D, F, I, s, v, Q, R, N, P, ofVec]
    have := h0 0; have := h0 1; have := h0 2; have := h0 3; have := h0 4; have := h0 5
    have := h0 6
    fun_prop

theorem cd_dataMap : ContDiff ℝ ⊤ dataMap := by
  have h0 : ∀ i : Fin 7, ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => x i) := fun i => by fun_prop
  have c1 := cd_cc 1 (by norm_num); have c2 := cd_cc 2 (by norm_num)
  have c3 := cd_cc 3 (by norm_num); have c4 := cd_cc 4 (by norm_num)
  have c5 := cd_cc 5 (by norm_num); have c6 := cd_cc 6 (by norm_num)
  have c7 := cd_cc 7 (by norm_num); have c8 := cd_cc 8 (by norm_num)
  have c9 := cd_cc 9 (by norm_num)
  have hP1 : ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => P1 (ofVec x).cc) := by simp only [P1]; fun_prop
  have hP2 : ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => P2 (ofVec x).cc) := by simp only [P2]; fun_prop
  have hP3 : ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => P3 (ofVec x).cc) := by simp only [P3]; fun_prop
  have hP4 : ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => P4 (ofVec x).cc) := by simp only [P4]; fun_prop
  have hP5 : ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => P5 (ofVec x).cc) := by simp only [P5]; fun_prop
  have hP6 : ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => P6 (ofVec x).cc) := by simp only [P6]; fun_prop
  have hP7 : ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => P7 (ofVec x).cc) := by simp only [P7]; fun_prop
  have hP8 : ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => P8 (ofVec x).cc) := by simp only [P8]; fun_prop
  have hP9 : ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => P9 (ofVec x).cc) := by simp only [P9]; fun_prop
  have hf : ContDiff ℝ ⊤ (fun x : Fin 7 → ℝ => (ofVec x).f) := h0 0
  rw [contDiff_pi]
  intro i
  fin_cases i
  · have : (fun x : Fin 7 → ℝ => dataMap x 0) = fun x => (ofVec x).f ^ 1 * P1 (ofVec x).cc := by
      funext x; exact traceSum_P _ 1 (tr1 _)
    simp only [Fin.zero_eta, Fin.isValue]; rw [this]; fun_prop
  · have : (fun x : Fin 7 → ℝ => dataMap x 1) = fun x => (ofVec x).f ^ 2 * P2 (ofVec x).cc := by
      funext x; exact traceSum_P _ 2 (tr2 _)
    simp only [Fin.mk_one, Fin.isValue]; rw [this]; fun_prop
  · have : (fun x : Fin 7 → ℝ => dataMap x 2) = fun x => (ofVec x).f ^ 4 * P4 (ofVec x).cc := by
      funext x; exact traceSum_P _ 4 (tr4 _)
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this]; fun_prop
  · have : (fun x : Fin 7 → ℝ => dataMap x 3) = fun x => (ofVec x).f ^ 9 * P9 (ofVec x).cc := by
      funext x; exact traceSum_P _ 9 (tr9 _)
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this]; fun_prop
  · have : (fun x : Fin 7 → ℝ => dataMap x 4) = fun x => (ofVec x).Nn := by
      funext x; exact moment1 _
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this]
    simp only [Nn, Hn, ofVec]; fun_prop
  · have : (fun x : Fin 7 → ℝ => dataMap x 5) = fun x => (ofVec x).Nn * (ofVec x).An := by
      funext x; exact moment2 _
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this]
    simp only [Nn, An, Zn, Qn, Hn, ofVec]; fun_prop
  · have : (fun x : Fin 7 → ℝ => dataMap x 6) =
        fun x => (ofVec x).Nn * ((ofVec x).An ^ 2 + (ofVec x).Ln) := by
      funext x; exact moment3 _
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this]
    simp only [Nn, An, Zn, Qn, Rn, Ln, un, ln, Hn, ofVec]; fun_prop

end
end Parameters
end GHUX.Spectral
