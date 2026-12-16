/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParSaturado

/-!
# Los seis triángulos independientes de K₅

Modelamos únicamente los datos necesarios de una subdivisión de K₅.
Desde una raíz se dan cuatro recorridos hasta los otros polos y un
recorrido por cada par de estos. Se pide que cada recorrido sea un
sendero y que el de cada par tenga una arista privada respecto de los
demás y de los cuatro radios. No hace falta disjunción de vértices.
Esos datos ya fuerzan seis bits independientes en el espacio de ciclos
del grafo ambiente finito. No se demuestra el teorema de Kuratowski.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Exclusión de K₅ a rango cinco en la cota inferior del Teorema 9.

## Main results

* `independent_even`: Aristas privadas en conjuntos pares dan una cota inferior para el rango.
* `Five.rank_six`: Seis o más unidades de rango ante los datos de K₅.
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open SimpleGraph Multiplicidad.Betti Multiplicidad.Cuota
open Multiplicidad.Saturacion Multiplicidad.Paridad
open scoped symmDiff Classical
noncomputable section

variable {V : Type} [DecidableEq V] {H : SimpleGraph V}

theorem independent_even [Fintype V] {I : Type} [Fintype I] (T : I → Finset (Sym2 V))
    (ok : ∀ i, T i ∈ evens (edges H)) (e : I → Sym2 V)
    (read : ∀ i j, e j ∈ T i ↔ j = i) : Fintype.card I ≤ betti H := by
  let E := evens (edges H)
  have pick : ∀ A : Finset I, ∃ U : E, ∀ j, e j ∈ U.val ↔ j ∈ A := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have h : ∅ ∈ E := mem_evens.mpr ⟨Finset.empty_subset _,fun _ => Finset.sum_empty⟩
      exact ⟨⟨∅,h⟩,fun _ => by simp⟩
    | @insert i A hi ih =>
      obtain ⟨U,hu⟩ := ih
      obtain ⟨sa,ea⟩ := mem_evens.mp U.property
      obtain ⟨sb,eb⟩ := mem_evens.mp (ok i)
      have good : U.val ∆ T i ∈ E :=
        mem_evens.mpr ⟨Finset.symmDiff_subset_union.trans (Finset.union_subset sa sb),
          even_diff ea eb⟩
      refine ⟨⟨_,good⟩,fun j => ?_⟩
      change e j ∈ U.val ∆ T i ↔ j ∈ insert i A
      by_cases h : j = i
      · subst j
        simp [Finset.mem_symmDiff,hu,read,hi]
      · simp [Finset.mem_symmDiff,hu,read,h]
  choose f hf using pick
  have inj : Function.Injective f := by
    intro A B h
    ext j
    rw [← hf A,← hf B,h]
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_finset,Fintype.card_coe] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le.trans (even_card_le H))

abbrev Chord := {p : Fin 4 × Fin 4 // p.1 < p.2}

structure Five (H : SimpleGraph V) where
  root : V
  pole : Fin 4 → V
  spoke : ∀ i, H.Walk root (pole i)
  link : ∀ i : Chord, H.Walk (pole i.val.1) (pole i.val.2)
  trailS : ∀ i, (spoke i).IsTrail
  trailL : ∀ i, (link i).IsTrail
  anchor : Chord → Sym2 V
  mark : ∀ i j, anchor j ∈ (link i).edges ↔ j = i
  off : ∀ i j, anchor j ∉ (spoke i).edges

theorem Five.rank_six [Fintype V] (D : Five H) : 6 ≤ betti H := by
  let F (i : Chord) := (D.link i).edges.toFinset
  let S (i : Fin 4) := (D.spoke i).edges.toFinset
  let T (i : Chord) := F i ∆ (S i.val.1 ∆ S i.val.2)
  have good (i : Chord) : T i ∈ evens (edges H) := by
    apply mem_evens.mpr
    constructor
    · have sub (j : Fin 4) : S j ⊆ edges H := fun _ h =>
        mem_edges.mpr ((D.spoke j).edges_subset_edgeSet (List.mem_toFinset.mp h))
      exact Finset.symmDiff_subset_union.trans (Finset.union_subset
        (fun _ h => mem_edges.mpr ((D.link i).edges_subset_edgeSet (List.mem_toFinset.mp h)))
        (Finset.symmDiff_subset_union.trans (Finset.union_subset (sub _) (sub _))))
    · intro x
      have rs (j : Fin 4) : (∑ e ∈ S j, pulse x e) =
          point x D.root + point x (D.pole j) :=
        trail_parity _ (D.trailS j).edges_nodup x
      have rl : (∑ e ∈ F i, pulse x e) =
          point x (D.pole i.val.1) + point x (D.pole i.val.2) :=
        trail_parity _ (D.trailL i).edges_nodup x
      have both : (∑ e ∈ S i.val.1 ∆ S i.val.2, pulse x e) =
          point x (D.pole i.val.1) + point x (D.pole i.val.2) := by
        rw [pulse_add,rs,rs,add_add_add_comm,ZModModule.add_self,zero_add]
      unfold T
      rw [pulse_add,rl,both,ZModModule.add_self]
  have read (i j : Chord) : D.anchor j ∈ T i ↔ j = i := by
    simp [T,Finset.mem_symmDiff,F,S,D.mark,D.off]
  have count : Fintype.card Chord = 6 := by decide +kernel
  rw [← count]
  exact independent_even T good D.anchor read

end

end Multiplicidad.Subdivision
