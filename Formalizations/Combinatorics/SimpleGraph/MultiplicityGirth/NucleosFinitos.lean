/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CodigosEnteros
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Núcleos finitos y truncamiento de longitudes

Cada núcleo se da por una familia finita no vacía de conjuntos no
vacíos de aristas. Las aristas son identificadores, de modo que un ciclo
puede ser un lazo o un par de aristas paralelas. El recorte de cada
longitud entera a d conserva las restricciones de ciclo y nunca aumenta
el coste, incluso si hay longitudes nulas. El recorte da un conjunto
acotado para los programas enteros del artículo. Aquí no se justifica
que una familia de grafos admita la reducción a esos núcleos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primer paso de la periodicidad directa de códigos. Control de la hipótesis de acotación señalada en EQ559.

## Main results

* `fits_cap`: El truncamiento a d conserva todas las cotas de los ciclos.
* `cost_cap`: El truncamiento preserva la cota superior de coste.
* `fits_add`: Suma de dos soluciones en el mismo núcleo.
* `fits_scale`: Dilatación entera de una solución factible.
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open scoped Classical

structure Core (E : Type) where
  cycles : Finset (Finset E)
  cyclic : cycles.Nonempty
  proper : ∀ C ∈ cycles, C.Nonempty

variable {E : Type} {A : Core E} {d j : Nat} {x y : E → Nat}

def Fits (A : Core E) (d : Nat) (x : E → Nat) : Prop :=
  ∀ C ∈ A.cycles, d ≤ ∑ e ∈ C, x e

def cost [Fintype E] {R : Type} [AddCommMonoid R] (x : E → R) : R :=
  ∑ e, x e

theorem fits_const (A : Core E) (d : Nat) : Fits A d (fun _ => d) := by
  intro C hC
  obtain ⟨e,he⟩ := A.proper C hC
  exact Finset.single_le_sum (f := fun _ => d) (fun _ _ => Nat.zero_le _) he

theorem fits_cap (hx : Fits A d x) : Fits A d (fun e => min (x e) d) := by
  intro C hC
  by_cases below : ∀ e ∈ C, x e ≤ d
  · have eq := Finset.sum_congr (s₁ := C) rfl (fun e he => min_eq_left (below e he))
    exact eq.ge.trans' (hx C hC)
  · push Not at below
    obtain ⟨e,he,big⟩ := below
    exact (min_eq_right big.le).ge.trans
      (Finset.single_le_sum (f := fun a => min (x a) d) (fun _ _ => Nat.zero_le _) he)

theorem fits_add (hx : Fits A d x) (hy : Fits A j y) :
    Fits A (d+j) (fun e => x e + y e) := by
  intro C hC
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add (hx C hC) (hy C hC)

theorem fits_scale (hx : Fits A d x) (k : Nat) :
    Fits A (d*k) (fun e => x e * k) := by
  intro C hC
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right k (hx C hC)

variable [Fintype E]

theorem cost_cap (x : E → Nat) (d : Nat) : cost (fun e => min (x e) d) ≤ cost x :=
  Finset.sum_le_sum (fun _ _ => min_le_left _ _)

theorem cost_lb (hx : Fits A d x) : d ≤ cost x := by
  obtain ⟨C,hC⟩ := A.cyclic
  exact (hx C hC).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ C) (fun _ _ _ => Nat.zero_le _))

end Multiplicidad.Nucleos
