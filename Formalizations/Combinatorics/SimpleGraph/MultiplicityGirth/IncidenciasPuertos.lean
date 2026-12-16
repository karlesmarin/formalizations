/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DesdoblarPuertos

/-!
# Cada incidencia se contabiliza en el puerto asignado

Para cualquier etiquetado binario de las incidencias, se
identifica la estrella de cada puerto tras proyectar. Su número
de aristas es el número de incidencias del vértice en esa etiqueta,
y su positividad caracteriza la pertenencia al soporte. No se
supone que la etiqueta provenga de una pareja de caminos o ciclos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Interfaz de grados del grafo de puertos para dividir las incidencias de los dos colores.

## Main results

* `port_star`: Las aristas incidentes se proyectan exactamente al filtro por etiqueta.
* `port_count`: Número exacto de incidencias de cada puerto.
* `port_support`: Caracterización de los puertos no aislados.
-/

@[expose] public section

namespace Multiplicidad.Puertos

open SimpleGraph Multiplicidad.Cuota
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] (H : SimpleGraph V) (t : Tag V)

theorem port_star (x : V) (b : Bool) :
    (Cuota.star (edges (splitGraph H t)) (x,b)).image (project V) =
      (Cuota.star (edges H) x).filter (fun e => t x e = b) := by
  ext e
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨edge,hit⟩ := Finset.mem_filter.mp hf
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hit
    have q : (splitGraph H t).Adj (x,b) y := mem_edges.mp edge
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_edges.mpr q.1,
      show x ∈ s(x,y.1) by simp⟩,q.2.1⟩
  · intro h
    obtain ⟨he,hb⟩ := Finset.mem_filter.mp h
    obtain ⟨edge,hit⟩ := Finset.mem_filter.mp he
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hit
    have q : H.Adj x y := mem_edges.mp edge
    refine Finset.mem_image.mpr ⟨s((x,b),(y,t y s(x,y))),Finset.mem_filter.mpr ⟨?_,by simp⟩,rfl⟩
    exact mem_edges.mpr (show (splitGraph H t).Adj (x,b) (y,t y s(x,y)) from ⟨q,hb,rfl⟩)

theorem port_count (x : V) (b : Bool) :
    hits (edges (splitGraph H t)) (x,b) =
      ((Cuota.star (edges H) x).filter (fun e => t x e = b)).card := by
  rw [← port_star H t x b]
  have inj : Set.InjOn (project V)
      (↑(Cuota.star (edges (splitGraph H t)) (x,b)) : Set (Sym2 (V × Bool))) := by
    intro e he f hf
    exact projection_inj H t (mem_edges.mp (Finset.mem_filter.mp he).1)
      (mem_edges.mp (Finset.mem_filter.mp hf).1)
  exact (Finset.card_image_of_injOn inj).symm

theorem port_support (x : V) (b : Bool) :
    (x,b) ∈ (splitGraph H t).support ↔ 0 < hits (edges (splitGraph H t)) (x,b) := by
  constructor
  · rintro ⟨y,h⟩
    exact Finset.card_pos.mpr ⟨s((x,b),y),Finset.mem_filter.mpr ⟨mem_edges.mpr h,by simp⟩⟩
  · intro h
    obtain ⟨e,he⟩ := Finset.card_pos.mp h
    obtain ⟨a,m⟩ := Finset.mem_filter.mp he
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp m
    exact ⟨y,mem_edges.mp a⟩

end Multiplicidad.Puertos
