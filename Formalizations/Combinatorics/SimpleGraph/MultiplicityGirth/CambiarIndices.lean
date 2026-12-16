/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.GradoBits
public import Mathlib.Data.Fintype.EquivFin

/-!
# Interpretación de las identificaciones de patrones

Dos matrices se pueden identificar si una permutación propuesta de k ≤ 16 etiquetas transforma una en la otra. Las cifras se comprueban por cobertura; la finitud convierte la sobreyección verificada en una biyección. El resultado devuelve una inyección explícita que lleva cada incidencia del hijo a una incidencia del padre, posiblemente invertida. La interpretación solo usa relaciones simétricas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Interfaz del comprobador de ramas sin hipótesis de corrección sobre las permutaciones aportadas por el buscador.

## Main results

* `permutation_labels`: Biyectividad de una lista de cifras que cubre todo el intervalo.
* `child_relabel`: Conservación de incidencias bajo la identificación aceptada.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

theorem permutation_labels {p k : Nat} (ok : offered p k = mask k) :
    (∀ i < k, atNibble p i < k) ∧
    ∀ i < k, ∀ j < k, atNibble p i = atNibble p j → i = j := by
  have hits (i : Nat) : (∃ j < k, atNibble p j = i) ↔ i < k := by
    rw [← offered_bit,ok,mask_bit]
  have lt (i) (hi : i < k) := (hits _).mp ⟨i,hi,rfl⟩
  let f (i : Fin k) : Fin k := ⟨_,lt i.val i.isLt⟩
  have sur : Function.Surjective f := by
    intro i
    obtain ⟨j,hj,h⟩ := (hits i.val).mpr i.isLt
    exact ⟨⟨j,hj⟩,Fin.ext h⟩
  have inj := (Finite.injective_iff_surjective).mpr sur
  refine ⟨lt,fun i hi j hj h => ?_⟩
  exact congrArg Fin.val (inj (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) (Fin.ext h))

theorem permute_any {p k a i j : Nat} (hj : j < 16) :
    (permute k p a).testBit (16*i+j) = true ↔ i < k ∧ j < k ∧
      a.testBit (16*atNibble p j+atNibble p i) = true := by
  rw [permute,permRows_any _ _ _ _ _ hj,transpose_bit _ (nibble_lt _ _) hj,
    permRows_any _ _ _ _ _ (nibble_lt _ _)]

theorem child_relabel {p k a b : Nat} (hk : k ≤ 16)
    (shape : ∀ i < 16, ∀ j < 16, a.testBit (16*i+j) = true → i < k ∧ j < k)
    (sym : ∀ i < 16, ∀ j < 16, a.testBit (16*i+j) = true → a.testBit (16*j+i) = true)
    (pass : equalUpTo k p a b = true) :
    ∃ f : Nat → Nat, (∀ i < k, f i < k) ∧ (∀ i < k, ∀ j < k, f i = f j → i = j) ∧
      (∀ i < 16, ∀ j < 16, b.testBit (16*i+j) = true →
        i < k ∧ j < k ∧ a.testBit (16*f i+f j) = true ∧ b.testBit (16*j+i) = true) := by
  unfold equalUpTo at pass
  split at pass
  · have eq := beq_iff_eq.mp pass
    subst b
    exact ⟨id,fun _ h => h,fun _ _ _ _ h => h,fun i hi j hj h =>
      ⟨(shape i hi j hj h).1,(shape i hi j hj h).2,h,sym i hi j hj h⟩⟩
  obtain ⟨cover,e⟩ := Bool.and_eq_true_iff.mp pass
  have eq := beq_iff_eq.mp e
  subst b
  obtain ⟨small,inj⟩ := permutation_labels (beq_iff_eq.mp cover)
  refine ⟨atNibble p,small,inj,?_⟩
  intro i hi j hj h
  obtain ⟨ik,jk,edge⟩ := (permute_any hj).mp h
  have back := sym _ ((small j jk).trans_le hk) _ ((small i ik).trans_le hk) edge
  exact ⟨ik,jk,back,(permute_any hi).mpr ⟨jk,ik,back⟩⟩

end Multiplicidad.TablaCubica
