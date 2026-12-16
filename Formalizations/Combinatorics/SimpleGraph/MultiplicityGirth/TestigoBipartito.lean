/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PotencialesTabla
public import Mathlib.Data.Fin.VecNotation

/-!
# Testigo sistólico de rango 9 mediante el grafo bipartito completo K₄,₄

Se toman dos partes de cuatro vértices y todas las aristas entre partes con longitudes unitarias. La tabla consta de 8 vértices y 16 aristas. Los potenciales certifican una cintura de al menos 4 y, por tanto, un precio c_9≤4.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Testigo explícito del valor superior de coste de la tabla de Kennard, Wiemeler y Wilking. No se presupone que los autores utilicen este mismo grafo. Los datos se prepararon con NetworkX mediante complete_bipartite_graph(4,4) y distancias tras suprimir una arista. Lean verifica los saltos enteros de todas las filas por reducción de núcleo, sin confiar en el generador ni en la denominación del grafo.

## Main results

* `complete44_checked`: Verificación de cada salto y de cada arista por el núcleo
* `complete44_upper`: Cota superior del coste mediante el grafo certificado
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Sistole
noncomputable section

def complete44Graph : Multi (Fin 8) (Fin 16) :=
  ⟨![0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3],
   ![4,5,6,7,4,5,6,7,4,5,6,7,4,5,6,7]⟩

def complete44Rows : Fin 16 → Fin 8 → Nat :=
  ![![0,2,2,2,3,1,1,1],
    ![0,2,2,2,1,3,1,1],
    ![0,2,2,2,1,1,3,1],
    ![0,2,2,2,1,1,1,3],
    ![2,0,2,2,3,1,1,1],
    ![2,0,2,2,1,3,1,1],
    ![2,0,2,2,1,1,3,1],
    ![2,0,2,2,1,1,1,3],
    ![2,2,0,2,3,1,1,1],
    ![2,2,0,2,1,3,1,1],
    ![2,2,0,2,1,1,3,1],
    ![2,2,0,2,1,1,1,3],
    ![2,2,2,0,3,1,1,1],
    ![2,2,2,0,1,3,1,1],
    ![2,2,2,0,1,1,3,1],
    ![2,2,2,0,1,1,1,3]]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem complete44_checked : Potential complete44Graph 4 complete44Rows := by
  unfold Potential
  decide +kernel

theorem complete44_upper : c 9 ≤ 4 := by
  have h := potential_price (by decide) (by decide : 0 < 9) (by decide)
    (by decide) complete44_checked
  norm_num at h
  linarith

end

end Multiplicidad.KWW
