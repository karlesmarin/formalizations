/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteDirec2
public import Formalizations.Physics.GHUX.SieteLipschitz
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Injectivity of the derivative of `dataMap` (GHU X, T9, gap H4(b,c))

`HasStrictFDerivAt` of `dataMap` at each point (by `ContDiff`) and zero kernel of
`fderiv ℝ dataMap x` on the subbox: one scales to `f = 1` by homogeneity (`dataMap_scl`) and
applies `kernel_real`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters
open GHUX.Siete
noncomputable section

theorem dataMap_hasStrictFDerivAt (x : Fin 7 → ℝ) :
    HasStrictFDerivAt dataMap (fderiv ℝ dataMap x) x :=
  (cd_dataMap.contDiffAt (x := x)).hasStrictFDerivAt (by simp)

theorem scl_line (c : ℝ) (x v : Fin 7 → ℝ) (τ : ℝ) :
    scl c x + τ • scl c v = scl c (x + τ • v) := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [scl]; ring
  · simp [scl, Function.update, hi]

theorem fderiv_ker {mmin : ℝ} (hm : 0 < mmin) {x : Fin 7 → ℝ} (hx : x ∈ subBox mmin)
    {v : Fin 7 → ℝ} (h : fderiv ℝ dataMap x v = 0) : v = 0 := by
  obtain ⟨hbox, hmm⟩ := hx
  have hf : (500 : ℝ) ≤ x 0 := hbox.f.1
  have hx0 : x 0 ≠ 0 := by intro h0; rw [h0] at hf; norm_num at hf
  set c : ℝ := 1 / x 0 with hc
  have hcx : c * x 0 = 1 := by rw [hc]; field_simp
  have hdiff : DifferentiableAt ℝ dataMap x := (cd_dataMap.differentiable (by simp)) x
  have hline : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hD : HasDerivAt (fun τ : ℝ => dataMap (x + τ • v)) (fderiv ℝ dataMap x v) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hDi : ∀ i : Fin 7, HasDerivAt (fun τ : ℝ => dataMap (x + τ • v) i) 0 0 := by
    intro i
    have := (hasDerivAt_pi.mp hD) i
    simpa [h] using this
  have hpw : ∀ i : Fin 7, ∃ k : ℕ, ∀ z : Fin 7 → ℝ, dataMap (scl c z) i = c ^ k * dataMap z i := by
    intro i
    have H := fun z => dataMap_scl c z
    fin_cases i
    · exact ⟨1, fun z => by simpa using (H z).1⟩
    · exact ⟨2, fun z => (H z).2.1⟩
    · exact ⟨4, fun z => (H z).2.2.1⟩
    · exact ⟨9, fun z => (H z).2.2.2.1⟩
    · exact ⟨2, fun z => (H z).2.2.2.2.1⟩
    · exact ⟨4, fun z => (H z).2.2.2.2.2.1⟩
    · exact ⟨6, fun z => (H z).2.2.2.2.2.2⟩
  have hy0 : scl c x 0 = 1 := by simp [scl, hcx]
  have hpp : ∀ τ : ℝ, ofVec (scl c x + τ • scl c v) = pp (scl c x 1) (scl c x 2) (scl c x 3)
      (scl c x 4) (scl c x 5) (scl c x 6) (scl c v 0) (scl c v 1) (scl c v 2) (scl c v 3)
      (scl c v 4) (scl c v 5) (scl c v 6) τ := by
    intro τ
    simp [ofVec, pp, hy0]
  have hE : ∀ i : Fin 7, deriv (fun τ : ℝ => (pp (scl c x 1) (scl c x 2) (scl c x 3)
      (scl c x 4) (scl c x 5) (scl c x 6) (scl c v 0) (scl c v 1) (scl c v 2) (scl c v 3)
      (scl c v 4) (scl c v 5) (scl c v 6) τ).sevenData i) 0 = 0 := by
    intro i
    obtain ⟨k, hk⟩ := hpw i
    have e : (fun τ : ℝ => (pp (scl c x 1) (scl c x 2) (scl c x 3)
      (scl c x 4) (scl c x 5) (scl c x 6) (scl c v 0) (scl c v 1) (scl c v 2) (scl c v 3)
      (scl c v 4) (scl c v 5) (scl c v 6) τ).sevenData i) =
        fun τ : ℝ => c ^ k * dataMap (x + τ • v) i := by
      funext τ
      rw [← hpp τ, scl_line]
      exact hk _
    rw [e]
    simpa using ((hDi i).const_mul (c ^ k)).deriv
  have e0 := hE 0
  have e1 := hE 1
  have e2 := hE 2
  have e3 := hE 3
  have e4 := hE 4
  have e5 := hE 5
  have e6 := hE 6
  rw [d_sd0] at e0
  rw [d_sd1] at e1
  rw [d_sd4] at e4
  have s1 : scl c x 1 = x 1 := by simp [scl]
  have s2 : scl c x 2 = x 2 := by simp [scl]
  have s3 : scl c x 3 = x 3 := by simp [scl]
  have s4 : scl c x 4 = x 4 := by simp [scl]
  have s5 : scl c x 5 = x 5 := by simp [scl]
  have s6 : scl c x 6 = x 6 := by simp [scl]
  obtain ⟨ht0, ht1⟩ := hbox.t
  obtain ⟨hq0, hq1⟩ := hbox.q
  obtain ⟨hr0, hr1⟩ := hbox.r
  obtain ⟨ha0, ha1⟩ := hbox.a
  obtain ⟨hb0, hb1⟩ := hbox.b
  have hmx : mmin ≤ x 4 := hmm
  have hk := kernel_real (t := scl c x 1) (q := scl c x 2) (r := scl c x 3) (m := scl c x 4)
    (a := scl c x 5) (b := scl c x 6)
    (by rw [s1]; have : (2 / 5 : ℝ) ≤ x 1 := ht0; norm_num; linarith)
    (by rw [s1]; have : x 1 ≤ 6 / 5 := ht1; norm_num; linarith)
    (by rw [s2]; have : (1 / 10 : ℝ) ≤ x 2 := hq0; norm_num; linarith)
    (by rw [s2]; have : x 2 ≤ 2 / 5 := hq1; norm_num; linarith)
    (by rw [s3]; have : (1 / 5 : ℝ) ≤ x 3 := hr0; norm_num; linarith)
    (by rw [s3]; have : x 3 ≤ 1 / 2 := hr1; norm_num; linarith)
    (by rw [s4]; linarith)
    (by rw [s5]; exact ha0) (by rw [s5]; exact ha1)
    (by rw [s6]; exact hb0) (by rw [s6]; exact hb1)
    e0 e1 e2 e3 e4 e5 e6
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := hk
  have hc0 : c ≠ 0 := by rw [hc]; exact one_div_ne_zero hx0
  ext i
  fin_cases i
  · have : c * v 0 = 0 := by simpa [scl] using k0
    simpa [hc0] using this
  · simpa [scl] using k1
  · simpa [scl] using k2
  · simpa [scl] using k3
  · simpa [scl] using k4
  · simpa [scl] using k5
  · simpa [scl] using k6

end
end Parameters
end GHUX.Spectral
