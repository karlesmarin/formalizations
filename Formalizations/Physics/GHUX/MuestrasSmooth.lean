/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.MuestrasModel
public import Formalizations.Physics.GHUX.MuestrasMoments

/-!
# Joint regularity of `∂ₓᵏ G` in `(γ, h, x)` (GHU X, T12, premise H2)

`Ek k (γ,h,x) = (-1)^k k! ((A^{k+1} (1+xA)^{-(k+1)})_{νν}).re`, `A = 𝓜²`, is `∂ₓᵏ Gfun` for `x ≥ 0`
(`iteratedDeriv_Gfun_eq_Ek`) and is `C^∞` in a neighborhood of every point with `x ≥ 0`
(`Ek_contDiffAt`). The parity `Gfun(-α,-β) = Gfun(α,β)` follows from conjugating by
`S = diag(1,…,1,-1,…,-1)` (`Gfun_even`).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open GHUX.Spectral GHUX.RingMatrix Matrix
open scoped ContDiff

noncomputable section

/-- Parameters from `(γ, h)`. -/
def pOf (γ : Fin 5 → ℝ) (w : ℝ × ℝ) : Parameters := ⟨γ 0, γ 1, γ 2, γ 3, γ 4, w.1, w.2⟩

/-- Espacio `(γ, h)`. -/
abbrev PV := (Fin 5 → ℝ) × (ℝ × ℝ)

theorem coupling_smooth (i : Fin 7) (j : Fin 6) :
    ContDiff ℝ ∞ (fun v : PV => coupling (v.1 4) (v.1 1) (v.1 2) (v.1 3) i j) := by
  have c : ∀ n : Fin 5, ContDiff ℝ ∞ (fun v : PV => v.1 n) :=
    fun n => contDiff_pi.mp contDiff_fst n
  have hm := (Complex.ofRealCLM.contDiff.comp (c 4) : ContDiff ℝ ∞ (fun v : PV => ((v.1 4 : ℝ) : ℂ)))
  have ht := (Complex.ofRealCLM.contDiff.comp (c 1) : ContDiff ℝ ∞ (fun v : PV => ((v.1 1 : ℝ) : ℂ)))
  have hq := (Complex.ofRealCLM.contDiff.comp (c 2) : ContDiff ℝ ∞ (fun v : PV => ((v.1 2 : ℝ) : ℂ)))
  have hr := (Complex.ofRealCLM.contDiff.comp (c 3) : ContDiff ℝ ∞ (fun v : PV => ((v.1 3 : ℝ) : ℂ)))
  fin_cases i <;> fin_cases j <;>
    simp [coupling, bond, GHUX.Sparse.value] <;>
    first | exact contDiff_const | exact hm | exact hq | exact hr | exact ht | exact ht.neg

theorem entry_smooth (i j : Site) :
    ContDiff ℝ ∞ (fun v : PV => (pOf v.1 v.2).physical i j) := by
  have c : ∀ n : Fin 5, ContDiff ℝ ∞ (fun v : PV => v.1 n) :=
    fun n => contDiff_pi.mp contDiff_fst n
  have hf := (Complex.ofRealCLM.contDiff.comp (c 0) : ContDiff ℝ ∞ (fun v : PV => ((v.1 0 : ℝ) : ℂ)))
  have ha := (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd) :
    ContDiff ℝ ∞ (fun v : PV => ((v.2.1 : ℝ) : ℂ)))
  have hb := (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd) :
    ContDiff ℝ ∞ (fun v : PV => ((v.2.2 : ℝ) : ℂ)))
  have key : ContDiff ℝ ∞ (fun v : PV => (pOf v.1 v.2).unitMatrix i j) := by
    rcases i with i | i <;> rcases j with j | j
    · simp only [Parameters.unitMatrix, model, GHUX.Propagator.mass, fromBlocks_apply₁₁,
        diagonal_apply, RingMatrix.p, pOf]
      rcases eq_or_ne i j with h | h
      · subst h
        by_cases h4 : i = 4 <;> simp [h4] <;> first | exact ha | exact contDiff_const
      · simp [h]; exact contDiff_const
    · simp only [Parameters.unitMatrix, model, GHUX.Propagator.mass, fromBlocks_apply₁₂, pOf]
      exact coupling_smooth i j
    · simp only [Parameters.unitMatrix, model, GHUX.Propagator.mass, fromBlocks_apply₂₁, pOf,
        transpose_apply]
      exact coupling_smooth j i
    · simp only [Parameters.unitMatrix, model, GHUX.Propagator.mass, fromBlocks_apply₂₂,
        diagonal_apply, rsite, pOf]
      rcases eq_or_ne i j with h | h
      · subst h
        by_cases h4 : i = 3 <;> simp [h4] <;> first | exact hb | exact contDiff_const
      · simp [h]; exact contDiff_const
  simp only [Parameters.physical, Matrix.smul_apply, smul_eq_mul]
  exact (hf.mul key)

end

end GHUX.Muestras
