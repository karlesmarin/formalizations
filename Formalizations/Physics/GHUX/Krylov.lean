/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralRows

/-!
# Equivalence of samples and Krylov moments

The equality of the kernels is proved for positive samples at as many distinct points as there are
distinct eigenvalues of G. G is assumed Hermitian positive semidefinite, without requiring full
rank. The observability matrix uses powers from zero up to the dimension minus one, even if there
are fewer different eigenvalues.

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

def readout (G : Matrix L L ℂ) (C : Matrix S L ℂ) (z : L → ℂ) (x : ℝ) :=
  C *ᵥ ((translated G x)⁻¹ *ᵥ z)

def moment (G : Matrix L L ℂ) (C : Matrix S L ℂ) (z : L → ℂ) (k : ℕ) :=
  C *ᵥ (G^k *ᵥ z)

theorem row_tests (h : G.PosSemidef) (C : Matrix S L ℂ) (z : L → ℂ) (a : S)
    {t : Fin (count h) → ℝ} (ht : Function.Injective t) (hx : ∀ i, 0 < t i) :
    ((∀ i, readout G C z (t i) a = 0) ↔ ∀ x, 0 < x → readout G C z x a = 0) ∧
    ((∀ i, readout G C z (t i) a = 0) ↔
      ∀ k : Fin (Fintype.card L), moment G C z k a = 0) := by
  obtain ⟨v,hv⟩ := grouped h C z a
  have hr {x : ℝ} (hp : 0 < x) :
      readout G C z x a = ∑ i, v i * ((x:ℂ)+pole h i)⁻¹ := by
    rw [readout,← spectral_resolvent h hp,hv]
  have hm (k : ℕ) : moment G C z k a = ∑ i, v i * (pole h i)^k := by
    rw [moment,← spectral_power h k,hv]
  have hu : Function.Injective (fun i => (t i:ℂ)) := Complex.ofReal_injective.comp ht
  have he : (∀ i, readout G C z (t i) a = 0) ↔ v = 0 := by
    rw [← residues v (pole_injective h) hu (fun i => pole_regular h (hx i))]
    exact forall_congr' fun i => by rw [hr (hx i)]
  rw [he]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hz x hp
    simp [hr hp,hz]
  · intro hz
    exact he.mp fun i => hz _ (hx i)
  · intro hz k
    simp [hm,hz]
  · intro hz
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (pole_injective h)
    intro k
    rw [← hm]
    exact hz (k.castLE (count_le h))

theorem sample_tests (h : G.PosSemidef) (C : Matrix S L ℂ) (z : L → ℂ)
    {t : Fin (count h) → ℝ} (ht : Function.Injective t) (hx : ∀ i, 0 < t i) :
    ((∀ i, readout G C z (t i) = 0) ↔ ∀ x, 0 < x → readout G C z x = 0) ∧
    ((∀ i, readout G C z (t i) = 0) ↔
      ∀ k : Fin (Fintype.card L), moment G C z k = 0) := by
  have he := fun a => row_tests h C z a ht hx
  constructor
  · constructor
    · intro hz x hp
      exact funext fun a => (he a).1.mp (fun i => congrFun (hz i) a) x hp
    · exact fun hz i => hz (t i) (hx i)
  · constructor
    · intro hz k
      exact funext fun a => (he a).2.mp (fun i => congrFun (hz i) a) k
    · intro hz i
      exact funext fun a => (he a).2.mpr (fun k => congrFun (hz k) a) i

variable {E : Type*}

def stack (G : Matrix L L ℂ) (C : Matrix S L ℂ) (J : Matrix L E ℂ) :
    Matrix (Fin (Fintype.card L) × S) E ℂ :=
  Matrix.of fun i j => (C * G^(i.1 : ℕ) * J) i.2 j

theorem stack_kernel [Fintype E] (G : Matrix L L ℂ) (C : Matrix S L ℂ)
    (J : Matrix L E ℂ) (z : E → ℂ) :
    stack G C J *ᵥ z = 0 ↔
      ∀ k : Fin (Fintype.card L), moment G C (J *ᵥ z) k = 0 := by
  have he (k : Fin (Fintype.card L)) (a : S) :
      (stack G C J *ᵥ z) (k,a) = moment G C (J *ᵥ z) k a := by
    rw [moment,mulVec_mulVec,mulVec_mulVec]
    rfl
  constructor
  · intro hz k
    funext a
    rw [← he,hz]
    rfl
  · intro hz
    funext ⟨k,a⟩
    rw [he,hz]
    rfl

end GHUX.Observability
