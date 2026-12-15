/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.Matrix.Mul

/-!
# Ducci III: the double orthogonal in a power of Z/m

Let `L` be an additive subgroup of `(Z/m)^r`. If `y · v = 0` for every `v` orthogonal to `L`, then
`y ∈ L`; hence, if every vector orthogonal to `L` is killed by `q`, then `q • y ∈ L` for all `y`.
The proof identifies the complex characters of `(Z/m)^r` with the maps `x ↦ exp(2πi x·v / m)` by
counting, and separates a point outside `L` by a character of the quotient. This is the double
orthogonal step used to describe the image of Galois; the Galois part of the proposition is not
formalized.

## Main results

* `DucciIIIBoxes.smul_mem_of_dual_killed`: if every vector orthogonal to a subgroup `L` of `(Z/m)^r` is killed by `q`, then `q • y ∈ L` for every `y`
* `DucciIIIBoxes.mem_of_forall_dual`: the double orthogonal of a subgroup `L` of `(Z/m)^r` is `L`

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; `prop:boxes`, proof.
-/

@[expose] public section

open Matrix

namespace DucciIIIBoxes

variable {m r : ℕ} [NeZero m]

/-- The character `t ↦ exp(2 π i t / m)` of `ZMod m`, as the value at `1` of the `t`-th character. -/
noncomputable def E (t : ZMod m) : ℂ := AddChar.zmodAddEquiv t 1

theorem E_add (a b : ZMod m) : E (a + b) = E a * E b := by
  simp [E, map_add, AddChar.add_apply]

theorem E_zero : E (0 : ZMod m) = 1 := by
  rw [E, map_zero]
  rfl

theorem E_injective : Function.Injective (E : ZMod m → ℂ) := by
  intro a b h
  apply AddChar.zmodAddEquiv.injective
  ext x
  have hx : x = x.val • (1 : ZMod m) := by simp
  rw [hx, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow]
  exact congrArg (· ^ x.val) h

/-- The character of `(ZMod m)^r` attached to `v`: `x ↦ exp(2 π i (x · v) / m)`. -/
noncomputable def charOf (v : Fin r → ZMod m) : AddChar (Fin r → ZMod m) ℂ where
  toFun x := E (x ⬝ᵥ v)
  map_zero_eq_one' := by simp [E_zero]
  map_add_eq_mul' x y := by simp [add_dotProduct, E_add]

theorem charOf_injective : Function.Injective (charOf : (Fin r → ZMod m) → _) := by
  intro v w h
  funext i
  have h1 := congrArg (fun ψ : AddChar (Fin r → ZMod m) ℂ => ψ (Pi.single i 1)) h
  simp only [charOf, AddChar.coe_mk] at h1
  have := E_injective h1
  simpa using this

theorem charOf_surjective : Function.Surjective (charOf : (Fin r → ZMod m) → _) := by
  have hb : Function.Bijective (charOf : (Fin r → ZMod m) → _) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨charOf_injective, by simp⟩
  exact hb.2

/-- Double orthogonal in `(ZMod m)^r`: if `y · v = 0` for every `v` orthogonal to the
subgroup `L`, then `y ∈ L`. -/
theorem mem_of_forall_dual (L : AddSubgroup (Fin r → ZMod m)) {y : Fin r → ZMod m}
    (h : ∀ v : Fin r → ZMod m, (∀ x ∈ L, x ⬝ᵥ v = 0) → y ⬝ᵥ v = 0) : y ∈ L := by
  by_contra hy
  have hne : (QuotientAddGroup.mk y : (Fin r → ZMod m) ⧸ L) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr hne
  obtain ⟨v, hv⟩ := charOf_surjective (ψ.compAddMonoidHom (QuotientAddGroup.mk' L))
  have hval : ∀ x, ψ (QuotientAddGroup.mk x) = E (x ⬝ᵥ v) := fun x => by
    have := congrArg (fun χ : AddChar (Fin r → ZMod m) ℂ => χ x) hv
    simpa [charOf] using this.symm
  have hv0 : ∀ x ∈ L, x ⬝ᵥ v = 0 := by
    intro x hx
    apply E_injective
    rw [← hval, E_zero, (QuotientAddGroup.eq_zero_iff x).mpr hx, AddChar.map_zero_eq_one]
  apply hψ
  rw [hval, h v hv0, E_zero]

/-- Smith-type consequence: if every vector orthogonal to `L` is killed by `q`, then
`q • (ZMod m)^r ⊆ L`. -/
theorem smul_mem_of_dual_killed (L : AddSubgroup (Fin r → ZMod m)) (q : ℕ)
    (h : ∀ v : Fin r → ZMod m, (∀ x ∈ L, x ⬝ᵥ v = 0) → q • v = 0)
    (y : Fin r → ZMod m) : q • y ∈ L := by
  apply mem_of_forall_dual
  intro v hv
  rw [smul_dotProduct, ← dotProduct_smul]
  simp [h v hv]

end DucciIIIBoxes
