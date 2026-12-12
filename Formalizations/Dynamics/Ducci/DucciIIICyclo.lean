module
public import Mathlib.NumberTheory.Cyclotomic.Gal

/-!
# Power automorphisms and conjugation in cyclotomic extensions


## Results and constructions

* `DucciIIICyclo.power_aut`
* `DucciIIICyclo.conjugation`
-/

@[expose] public section
namespace DucciIIICyclo

open IsCyclotomicExtension

variable {F : Type*} [Field F] [CharZero F]
variable {n : ℕ} [NeZero n] [hF : IsCyclotomicExtension {n} ℚ F]

include hF in
theorem power_aut (m : ℕ) (hm : Nat.Coprime m n) :
    ∃ σ : F ≃ₐ[ℚ] F, ∀ x : F, x^n = 1 → σ x = x^m := by
  have hζ := zeta_spec n ℚ F
  have hμ := hζ.pow_of_coprime m hm
  have hi := Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  refine ⟨fromZetaAut hμ hi, fun x hx => ?_⟩
  obtain ⟨j, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  rw [map_pow, fromZetaAut_spec, pow_right_comm]

include hF in
theorem conjugation :
    ∃ κ : F ≃ₐ[ℚ] F, (∀ x : F, x^n = 1 → κ x = x⁻¹) ∧
      ∀ (σ : F ≃ₐ[ℚ] F) (x : F), κ (σ x) = σ (κ x) := by
  have hζ := zeta_spec n ℚ F
  have hi := Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  let κ := fromZetaAut hζ.inv hi
  refine ⟨κ, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    rw [map_pow, show κ (zeta n ℚ F) = _ from fromZetaAut_spec hζ.inv hi, inv_pow]
  · intro σ x
    have hc : κ * σ = σ * κ := by
      apply hζ.autToPow_injective ℚ
      rw [map_mul, map_mul, mul_comm]
    exact congrArg (fun τ : F ≃ₐ[ℚ] F => τ x) hc
end DucciIIICyclo
