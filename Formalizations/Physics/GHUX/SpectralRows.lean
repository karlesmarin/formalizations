/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ResolventSamples
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Resolvent and moments on the reduced spectrum

For G Hermitian positive semidefinite, the coefficients of each eigenspace are summed, without a
hypothesis of simple spectrum. The same residues represent each row of the resolvent and that of
any power of G. It is not presupposed that the couplings or the residues are real.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Observability
open Matrix
open scoped ComplexConjugate

open scoped ComplexOrder
variable {L S : Type*} [Fintype L] [DecidableEq L] {G : Matrix L L ℂ}

def modes (h : G.PosSemidef) (i : L) : ℂ := h.1.eigenvalues i
def spectrumList (h : G.PosSemidef) := Finset.univ.image (modes h)
def count (h : G.PosSemidef) := Fintype.card ↥(spectrumList h)
def enumerate (h : G.PosSemidef) : Fin (count h) ≃ ↥(spectrumList h) :=
  (Fintype.equivFin _).symm
def pole (h : G.PosSemidef) (i : Fin (count h)) := (enumerate h i).val

theorem spectrumList_eq (h : G.PosSemidef) : ↑(spectrumList h) = spectrum ℂ G := by
  rw [h.1.spectrum_eq_image_range,spectrumList,Finset.coe_image,Finset.coe_univ,
    Set.image_univ,← Set.range_comp]
  rfl

theorem count_le (h : G.PosSemidef) : count h ≤ Fintype.card L := by
  rw [count,Fintype.card_coe,spectrumList]
  exact Finset.card_image_le.trans (le_of_eq (Finset.card_univ))

theorem pole_injective (h : G.PosSemidef) : Function.Injective (pole h) :=
  Subtype.val_injective.comp (enumerate h).injective

theorem modes_regular (h : G.PosSemidef) {x : ℝ} (hx : 0 < x) (i : L) :
    (x:ℂ) + modes h i ≠ 0 := by
  rw [modes,← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg hx (h.eigenvalues_nonneg i)).ne'

theorem pole_regular (h : G.PosSemidef) {x : ℝ} (hx : 0 < x) (i : Fin (count h)) :
    (x:ℂ) + pole h i ≠ 0 := by
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (show pole h i ∈ spectrumList h from
    (enumerate h i).property)
  rw [← hj]
  exact modes_regular h hx j

def spectral (h : G.PosSemidef) (f : ℂ → ℂ) :=
  (Unitary.conjStarAlgAut ℂ (Matrix L L ℂ) h.1.eigenvectorUnitary)
    (diagonal (f ∘ modes h))

def translated (G : Matrix L L ℂ) (x : ℝ) := (x:ℂ) • (1 : Matrix L L ℂ) + G

theorem spectral_power (h : G.PosSemidef) (k : ℕ) :
    spectral h (fun t => t^k) = G^k := by
  have he : spectral h id = G := h.1.spectral_theorem.symm
  have hk := congrArg (fun M => M ^ k) he
  dsimp only [spectral] at hk
  rw [← map_pow,diagonal_pow] at hk
  exact hk

theorem spectral_translate (h : G.PosSemidef) (x : ℝ) :
    spectral h (fun t => (x:ℂ) + t) = translated G x := by
  have he : spectral h id = G := h.1.spectral_theorem.symm
  have hd : (fun t => (x:ℂ) + t) ∘ modes h =
      (x:ℂ) • (1 : L → ℂ) + id ∘ modes h := by ext i; simp
  have ho : diagonal (1 : L → ℂ) = 1 := diagonal_one
  have ds (f g : L → ℂ) : diagonal (f+g) = diagonal f + diagonal g := (diagonal_add f g).symm
  rw [spectral,hd,ds,diagonal_smul,ho,map_add,map_smul,map_one]
  exact congrArg (fun A => (x:ℂ) • (1 : Matrix L L ℂ) + A) he

theorem spectral_solve (h : G.PosSemidef) {x : ℝ} (hx : 0 < x) :
    translated G x * spectral h (fun t => ((x:ℂ) + t)⁻¹) = 1 := by
  rw [← spectral_translate h,spectral,spectral,← map_mul,diagonal_mul_diagonal]
  have he : (fun i => ((x:ℂ)+modes h i) * ((x:ℂ)+modes h i)⁻¹) = (1 : L → ℂ) :=
    funext fun i => mul_inv_cancel₀ (modes_regular h hx i)
  have ho : diagonal (1 : L → ℂ) = 1 := diagonal_one
  simp only [Function.comp_apply,he,ho,map_one]

theorem spectral_resolvent (h : G.PosSemidef) {x : ℝ} (hx : 0 < x) :
    spectral h (fun t => ((x:ℂ) + t)⁻¹) = (translated G x)⁻¹ :=
  (Matrix.inv_eq_right_inv (spectral_solve h hx)).symm

theorem translated_inv (h : G.PosSemidef) {x : ℝ} (hx : 0 < x) :
    translated G x * (translated G x)⁻¹ = 1 := by
  rw [← spectral_resolvent h hx,spectral_solve h hx]

def groupIndex (h : G.PosSemidef) (i : L) : Fin (count h) :=
  (enumerate h).symm ⟨modes h i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

private theorem pole_index (h : G.PosSemidef) (i : L) :
    pole h (groupIndex h i) = modes h i := by
  simp [pole,groupIndex]

theorem grouped (h : G.PosSemidef) (C : Matrix S L ℂ) (z : L → ℂ) (a : S) :
    ∃ v : Fin (count h) → ℂ, ∀ f : ℂ → ℂ,
      (C *ᵥ (spectral h f *ᵥ z)) a = ∑ i, v i * f (pole h i) := by
  let U : Matrix L L ℂ := h.1.eigenvectorUnitary
  let w := fun i => (C*U) a i * (Uᴴ *ᵥ z) i
  refine ⟨fun j => ∑ i : {i // groupIndex h i = j}, w i,?_⟩
  intro f
  have hu : spectral h f = U * diagonal (f ∘ modes h) * Uᴴ :=
    Unitary.conjStarAlgAut_apply _ _
  rw [hu,← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec]
  change (∑ i, (C*U) a i * (diagonal (f ∘ modes h) *ᵥ Uᴴ *ᵥ z) i) = _
  rw [← Fintype.sum_fiberwise (groupIndex h)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hk := (congrArg (pole h) i.property).symm.trans (pole_index h i)
  rw [mulVec_diagonal,Function.comp_apply,hk]
  unfold w
  ring

end GHUX.Observability
