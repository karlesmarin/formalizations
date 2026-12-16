/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TraslacionNucleos

/-!
# Periodicidad directa bajo certificados de los núcleos

En una familia finita no vacía, si se proporcionan los certificados
escalados por núcleo y un paso p común para todos los de pendiente
mínima s/p, se prueban las dos cotas enteras, la igualdad en múltiplos
de p y la periodicidad eventual del exceso. El exceso se mide multiplicado
por p para trabajar en números naturales sin pérdida por truncamiento
en la resta. No se afirma que p sea el período mínimo, ni se presupone
que toda longitud de código gráfico se represente por esta familia.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Enlace con eventual_step de CodigosEnteros y las conclusiones de periodicidad del artículo en el modelo de núcleos.

## Main results

* `periodic`: Todas las cotas enteras y la estabilización para un certificado de precios.
* `scaled_period`: Exceso escalado periódico, acotado y de resta exacta.
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open Multiplicidad.CodigosEnteros

def excess (L : Nat → Nat) (p s d : Nat) := p*L d - s*d

def Period (L : Nat → Nat) (p s : Nat) : Prop :=
  0 < p ∧ 0 < s ∧
  (∀ d, ceiling (s*d) p ≤ L d ∧ L d ≤ s*ceiling d p) ∧
  (∀ j, L (p*j) = s*j) ∧
  (∃ D, 3 ≤ D ∧ ∀ d, D ≤ d → L (d+p) = L d+s)

variable {ι : Type} [Fintype ι] [Nonempty ι] {E : ι → Type} [∀ i, Fintype (E i)]
variable {A : ∀ i, Core (E i)} {p s : Nat} (P : Prices A p s)
include P

theorem periodic : Period (optimum A) p s := by
  obtain ⟨i,hi⟩ := P.active
  obtain ⟨z,hz,sz⟩ := P.clear i hi
  refine ⟨P.pos,P.pos.trans_le ((cost_lb hz).trans sz.le),rounded P,?_,?_⟩
  · intro j
    apply multiples_exact _ _ _ _ P.pos (scaled_error P _).1
    exact (rounded P _).2.trans (Nat.mul_le_mul_left s ((ceiling_le P.pos).mpr le_rfl))
  · obtain ⟨N,hN,step⟩ := eventual_step (optimum A) p s (threshold P) P.pos
      (fun d _ => (scaled_error P d).1) (fun _ hd => translate P hd)
    exact ⟨N,by unfold threshold at hN; omega,step⟩

theorem scaled_period :
    (∀ d, excess (optimum A) p s d + s*d = p*optimum A d ∧
      excess (optimum A) p s d ≤ s*(p-1)) ∧
    ∃ D, 3 ≤ D ∧ ∀ d, D ≤ d →
      excess (optimum A) p s (d+p) = excess (optimum A) p s d := by
  constructor
  · intro d
    obtain ⟨lo,hi⟩ := scaled_error P d
    unfold excess
    omega
  · obtain ⟨D,hD,step⟩ := (periodic P).2.2.2.2
    refine ⟨D,hD,fun d hd => ?_⟩
    unfold excess
    rw [step d hd,Nat.mul_add,Nat.mul_add,Nat.mul_comm s p]
    omega

end Multiplicidad.Nucleos
