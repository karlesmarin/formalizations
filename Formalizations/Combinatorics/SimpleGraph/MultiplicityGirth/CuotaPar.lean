/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotaVariable
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CinturaPar
public import Mathlib.Data.Finset.SymmDiff

/-!
# La cuota entera fuerza la estabilidad de las intersecciones al saturar

Se cuentan las incidencias de la diferencia simétrica antes de reducirlas
módulo dos. Si alternar cualquier subconjunto par conserva las cuotas exactas
de una selección, entonces la intersección de dos subconjuntos pares vuelve
a ser par. La hipótesis de que cualquier alteración par esté disponible
se deduce por separado de la igualdad en la cota de Betti.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Forma algebraica del argumento local de los bits del rango cuatro, siguiendo el borrador de saturación de 0074.

## Main results

* `hit_identity`: Recuento entero de incidencias tras una diferencia simétrica.
* `even_overlap`: La intersección es par cuando cada alternancia par preserva la cuota.
-/

@[expose] public section

namespace Multiplicidad.Saturacion

open Multiplicidad.Betti Multiplicidad.Cuota Multiplicidad.Paridad
open scoped symmDiff

variable {V : Type} [DecidableEq V]

theorem hit_identity (A B : Finset (Sym2 V)) (x : V) :
    hits (A ∆ B) x + 2 * hits (A ∩ B) x = hits A x + hits B x := by
  have q : Cuota.star (A ∆ B) x = Cuota.star A x ∆ Cuota.star B x := by
    ext e
    simp only [Cuota.star,Finset.mem_filter,Finset.mem_symmDiff]
    tauto
  have r : Cuota.star (A ∩ B) x = Cuota.star A x ∩ Cuota.star B x := by
    ext e
    simp only [Cuota.star,Finset.mem_filter,Finset.mem_inter]
    tauto
  have d : Disjoint (Cuota.star A x \ Cuota.star B x) (Cuota.star B x \ Cuota.star A x) := by
    simp only [Finset.disjoint_left,Finset.mem_sdiff]
    tauto
  unfold hits
  rw [q,r,Finset.symmDiff_def,Finset.card_union_of_disjoint d]
  have h := Finset.card_sdiff_add_card_inter (Cuota.star A x) (Cuota.star B x)
  have k := Finset.card_sdiff_add_card_inter (Cuota.star B x) (Cuota.star A x)
  rw [Finset.inter_comm] at k
  omega

theorem pulse_hits (A : Finset (Sym2 V)) (x : V) :
    (∑ e ∈ A, pulse x e) = (hits A x : ZMod 2) := by
  classical
  simp [pulse,hits,Cuota.star]

theorem pulse_add (A B : Finset (Sym2 V)) (x : V) :
    (∑ e ∈ A ∆ B, pulse x e) = (∑ e ∈ A, pulse x e) + ∑ e ∈ B, pulse x e := by
  have h := congrArg (fun n : Nat => (n : ZMod 2)) (hit_identity A B x)
  simp only [pulse_hits]
  simpa only [two_mul,Nat.cast_add,ZModModule.add_self, add_zero] using h

theorem even_diff {A B : Finset (Sym2 V)} (ha : EvenEdges A) (hb : EvenEdges B) :
    EvenEdges (A ∆ B) := by
  intro x
  rw [pulse_add,ha,hb,add_zero]

def AllToggles (E P : Finset (Sym2 V)) : Prop :=
  ∀ A ⊆ E, EvenEdges A → ∀ x, hits (P ∆ A) x = hits P x

theorem even_overlap {E P A B : Finset (Sym2 V)}
    (toggle : AllToggles E P) (sa : A ⊆ E) (sb : B ⊆ E)
    (ha : EvenEdges A) (hb : EvenEdges B) : EvenEdges (A ∩ B) := by
  intro x
  have sd := Finset.symmDiff_subset_union.trans (Finset.union_subset sa sb)
  have balanced (C : Finset (Sym2 V)) (sc : C ⊆ E) (hc : EvenEdges C) :
      2 * hits (P ∩ C) x = hits C x := by
    have := hit_identity P C x
    rw [toggle C sc hc x] at this
    omega
  have eq : P ∩ (A ∆ B) = (P ∩ A) ∆ (P ∩ B) := by
    ext e
    simp only [Finset.mem_inter,Finset.mem_symmDiff]
    tauto
  have eq' : (P ∩ A) ∩ (P ∩ B) = P ∩ (A ∩ B) := by
    ext e
    simp only [Finset.mem_inter]
    tauto
  have p := balanced _ sd (even_diff ha hb)
  rw [eq] at p
  have u := hit_identity (P ∩ A) (P ∩ B) x
  rw [eq'] at u
  have v := hit_identity A B x
  have w := balanced _ sa ha
  have z := balanced _ sb hb
  have even : hits (A ∩ B) x = 2 * hits (P ∩ (A ∩ B)) x := by omega
  rw [pulse_hits,even,two_mul,Nat.cast_add,ZModModule.add_self]

end Multiplicidad.Saturacion
