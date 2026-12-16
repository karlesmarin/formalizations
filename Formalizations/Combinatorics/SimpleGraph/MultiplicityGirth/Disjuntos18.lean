/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Poblacion18

/-!
# La lista de vértices de la construcción no tiene repeticiones

Se separan las etiquetas de los vértices del núcleo, los sitios de cada
pareja y los interiores de cada camino común. Los enlaces transversales
se distinguen por pareja, dirección y nivel. Los cinco enlaces antiguos
tienen extremos distintos por parejas de etiquetas. La ausencia de
repeticiones se prueba para la enumeración fija, antes de compararla con
los dieciocho recorridos concretos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Pruebas de disjunción de listas sobre las etiquetas de la construcción.

## Main results

* `separate_crosses`: Los interiores de los enlaces cortos no se repiten.
* `separate_parts`: Cada pareja aporta vértices distintos.
* `population_nodup`: No se duplica ninguna etiqueta de la población.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Semilla Multiplicidad.Pares Point

theorem clear_cable (g : Nat) (r : Road) : (cable g r).Nodup :=
  List.nodup_range.map (fun _ _ h => (Point.mid.inj h).2)

theorem disjoint_cable (g : Nat) {r s : Road} (h : r ≠ s) :
    (cable g r).Disjoint (cable g s) := by
  intro v hv hw
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
  obtain ⟨_,_,he⟩ := List.mem_map.mp hw
  exact h (Point.mid.inj he).1.symm

theorem separate_crosses (k : Fin 3) (n g : Nat) : (crosses k n g).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun j _ => (clear_cable _ _).append (clear_cable _ _) (disjoint_cable g (by simp)), ?_⟩
  apply List.nodup_range.imp
  intro j l ne v hv hw
  rcases List.mem_append.mp hv with u|u <;> rcases List.mem_append.mp hw with w|w <;>
    exact disjoint_cable _ (by simp [ne]) u w

theorem separate_spine (g : Nat) : (spine g).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => clear_cable _ _, ?_⟩
  have hn : links.Nodup := by decide
  apply hn.imp
  intro e f hef
  exact disjoint_cable g (fun h => hef (Road.base.inj h))

theorem separate_sites (t : Nat) : (newSites t).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro x
  rw [site_inventory]
  cases x <;> simp only [activeSite] <;> try split
  all_goals decide

theorem separate_parts (k : Fin 3) (t g : Nat) : (part k t g).Nodup := by
  have sites : ((newSites t).map (aux k)).Nodup :=
    (separate_sites t).map (fun _ _ h => (Point.aux.inj h).2)
  have no (r : Road) : ((newSites t).map (aux k)).Disjoint (cable g r) := by
    intro v hv hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨_,_,he⟩ := List.mem_map.mp hw
    contradiction
  have start := sites.append (clear_cable g (.cap k false)) (no _)
  have both : (((newSites t).map (aux k) ++ cable g (.cap k false)) ++
      cable g (.cap k true)).Nodup := by
    apply start.append (clear_cable _ _)
    intro v hv hw
    rcases List.mem_append.mp hv with u | u
    · exact no _ u hw
    · exact disjoint_cable _ (by simp) u hw
  apply both.append (separate_crosses _ _ _)
  intro v hv hw
  obtain ⟨_,_,hw'⟩ := List.mem_flatMap.mp hw
  rcases List.mem_append.mp hv with u|u
  · rcases List.mem_append.mp u with u|u
    · rcases List.mem_append.mp hw' with w|w <;> exact no _ u w
    · rcases List.mem_append.mp hw' with w|w <;> exact disjoint_cable _ (by simp) u w
  · rcases List.mem_append.mp hw' with w|w <;> exact disjoint_cable _ (by simp) u w

def owner : Point → Option (Fin 3)
  | aux k _ | mid (.cap k _) _ | mid (.cross k _ _) _ => some k
  | old _ | mid (.base _) _ => none

theorem own_part {k : Fin 3} {t g : Nat} {v : Point} (h : v ∈ part k t g) :
    owner v = some k := by
  simp only [part, crosses, cable, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with ((⟨_,_,rfl⟩|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|⟨_,_,⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩ <;> rfl

theorem own_base {g : Nat} {v : Point} (h : v ∈ (List.range 16).map old ++ spine g) :
    owner v = none := by
  simp only [spine, cable, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with ⟨_,_,rfl⟩|⟨_,_,⟨_,_,rfl⟩⟩ <;> rfl

theorem population_nodup (t g : Nat) : (population t g).Nodup := by
  have init : ((List.range 16).map old ++ spine g).Nodup := by
    apply (List.nodup_range.map (f := old) (fun _ _ h => Point.old.inj h)).append (separate_spine _)
    intro v hv hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨_,_,hw'⟩ := List.mem_flatMap.mp hw
    obtain ⟨_,_,he⟩ := List.mem_map.mp hw'
    contradiction
  refine List.Nodup.append ?_ (separate_parts _ _ _) ?_
  · refine List.Nodup.append ?_ (separate_parts _ _ _) ?_
    · apply init.append (separate_parts _ _ _)
      intro v u w
      exact nomatch ((own_base u).symm.trans (own_part w))
    · intro v u w
      rcases List.mem_append.mp u with h|h
      · exact nomatch ((own_base h).symm.trans (own_part w))
      · exact (by decide : (0 : Fin 3) ≠ 1) (Option.some.inj ((own_part h).symm.trans (own_part w)))
  · intro v u w
    rcases List.mem_append.mp u with h|h
    · rcases List.mem_append.mp h with h|h
      · exact nomatch ((own_base h).symm.trans (own_part w))
      · exact (by decide : (0 : Fin 3) ≠ 2) (Option.some.inj ((own_part h).symm.trans (own_part w)))
    · exact (by decide : (1 : Fin 3) ≠ 2) (Option.some.inj ((own_part h).symm.trans (own_part w)))

end Multiplicidad.Montaje
