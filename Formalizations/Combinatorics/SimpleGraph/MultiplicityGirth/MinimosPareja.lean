/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CinturaPareja
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.InferiorPareja

/-!
# Orden mínimo exacto de dos caminos o dos ciclos hamiltonianos

Para todo g≥3 se obtienen los mínimos N(g) y C(g) en grafos simples finitos de cintura al menos g. Dos caminos tienen los mismos extremos distintos. Los ciclos pueden partir de cualquier vértice. En ambos casos se exige distinción por conjunto de aristas. Con h≥2, la fórmula simultánea comprende g=2h y g=2h−1, con corrección uno exactamente cuando h es par y al menos cuatro.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La mínima factibilidad de cada orden se prueba por un testigo y una cota universal. Se admite un grafo portador con aristas adicionales. El paso a la unión exacta se verifica por restricción aparte.

## Main results

* `paths_least`: El mínimo se alcanza para dos caminos con extremos comunes
* `cycles_least`: El mínimo se alcanza para dos ciclos hamiltonianos
* `pair_main`: Las cuatro fórmulas del teorema principal sin premisas distintas de h≥2
-/

@[expose] public section

namespace Multiplicidad.Pareja

open Multiplicidad.Montaje

variable {g h : Nat}

theorem paths_least (hg : 3 ≤ g) : IsLeast (feasible 2 g) (value g 1) :=
  ⟨path_case hg (witness_girth hg 1),fun _ h => path_lower hg h⟩

theorem cycles_least (hg : 3 ≤ g) : IsLeast (cyclic g) (value g 0) :=
  ⟨cycle_case hg (witness_girth hg 0),fun _ h => cycle_lower hg h⟩

theorem N_exact (hg : 3 ≤ g) : N g = value g 1 := (paths_least hg).csInf_eq

theorem C_exact (hg : 3 ≤ g) : C g = value g 0 := (cycles_least hg).csInf_eq

theorem pair_main (hh : 2 ≤ h) :
    N (2*h) = h^2+1+correction h ∧
    N (2*h-1) = h^2-h+2+correction h*(h/2) ∧
    C (2*h) = h*(h+1) ∧
    C (2*h-1) = h^2+correction h*(h/2) := by
  have he : 3 ≤ 2*h := by omega
  have ho : 3 ≤ 2*h-1 := by omega
  rw [N_exact he,N_exact ho,C_exact he,C_exact ho,pow_two]
  exact ⟨(even_value hh).2,(odd_value hh).2,(even_value hh).1,(odd_value hh).1⟩

end Multiplicidad.Pareja
