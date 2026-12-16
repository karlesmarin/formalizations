/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CosteRectos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CargosPareja
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EmpaquetarPareja
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OrdenesPareja

/-!
# Cota inferior de orden de la pareja hamiltoniana

Para todo g natural al menos tres y todo grafo simple finito de cintura al menos g, dos caminos hamiltonianos con extremos comunes y conjuntos de aristas distintos requieren al menos value g 1 vértices. Dos ciclos hamiltonianos distintos por aristas requieren al menos value g 0, con puntos de partida libres. Las expresiones pares e impares de value se dan en OrdenPareja.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cota se formula para cada orden factible. La existencia de los órdenes mínimos y las igualdades de los ínfimos precisan testigos aparte.

## Main results

* `Duo.lower`: Cota inferior sin hipótesis sobre el tamaño de la diferencia simétrica
* `path_lower`: Cota en cada orden factible de dos caminos
* `cycle_lower`: Cota en cada orden factible de dos ciclos
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Montaje
open scoped ENat Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p g n : Nat}

theorem Duo.few (D : Duo G p) (hg : 3 ≤ g) (gir : (g : ℕ∞) ≤ G.egirth)
    (lo : D.r < g) : value g p ≤ Nat.card V := by
  obtain ⟨C⟩ := D.circle gir lo
  obtain ⟨I,fin,⟨T⟩⟩ := D.links
  have hp := D.mode
  exact few_differences hg (by omega) (D.radius gir) lo (C.total_len T gir)
    (C.charges T hg gir lo) (fun _ => C.parity T gir lo)

theorem Duo.lower (D : Duo G p) (hg : 3 ≤ g) (gir : (g : ℕ∞) ≤ G.egirth) :
    value g p ≤ Nat.card V := by
  rcases Nat.lt_or_ge D.r g with lo|hi
  · exact D.few hg gir lo
  · exact D.many hg gir hi

theorem path_lower (hg : 3 ≤ g) (h : n ∈ feasible 2 g) : value g 1 ≤ n := by
  obtain ⟨W,fin,dec,H,u,v,P,rfl,_,gir,hp,inj⟩ := h
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨D⟩ := duo_paths (hp 0) (hp 1) (inj.ne (by decide : (0 : Fin 2) ≠ 1))
  exact D.lower hg gir

theorem cycle_lower (hg : 3 ≤ g) (h : n ∈ cyclic g) : value g 0 ≤ n := by
  obtain ⟨W,fin,dec,H,u,v,P,Q,rfl,gir,hp,hq,ne⟩ := h
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨D⟩ := duo_cycles hp hq ne
  exact D.lower hg gir

end Multiplicidad.Pareja
