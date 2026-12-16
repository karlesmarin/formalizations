/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PotencialesTabla
public import Mathlib.Data.Fin.VecNotation

/-!
# Testigo sistólico de rango 8 mediante el grafo de Heawood

Se toma el grafo de Heawood con longitudes unitarias. Las etiquetas concretas del anillo y sus cuerdas están incluidas en la tabla de extremos. La tabla consta de 14 vértices y 21 aristas. Los potenciales certifican una cintura de al menos 6 y, por tanto, un precio c_8≤7/2.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Testigo de la sección 2 de Kennard, Wiemeler y Wilking. Los datos se prepararon con excovery.ciclos_digrafo.grafos y distancias tras suprimir una arista. Lean verifica los saltos enteros de todas las filas por reducción de núcleo, sin confiar en el generador ni en la denominación del grafo.

## Main results

* `heawood_checked`: Verificación de cada salto y de cada arista por el núcleo
* `heawood_upper`: Cota superior del coste mediante el grafo certificado
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Sistole
noncomputable section

def heawoodGraph : Multi (Fin 14) (Fin 21) :=
  ⟨![0,0,0,1,1,2,2,3,3,4,4,5,6,6,7,8,8,9,10,11,12],
   ![1,5,13,2,10,3,7,4,12,5,9,6,7,11,8,9,13,10,11,12,13]⟩

def heawoodRows : Fin 21 → Fin 14 → Nat :=
  ![![0,5,4,3,2,1,2,3,2,3,4,3,2,1],
    ![0,1,2,3,4,5,4,3,2,3,2,3,2,1],
    ![0,1,2,3,2,1,2,3,4,3,2,3,4,5],
    ![1,0,5,4,3,2,3,4,3,2,1,2,3,2],
    ![1,0,1,2,3,2,3,2,3,4,5,4,3,2],
    ![2,1,0,5,4,3,2,1,2,3,2,3,4,3],
    ![2,1,0,1,2,3,4,5,4,3,2,3,2,3],
    ![3,2,1,0,5,4,3,2,3,4,3,2,1,2],
    ![3,2,1,0,1,2,3,2,3,2,3,4,5,4],
    ![4,3,2,1,0,5,4,3,2,1,2,3,2,3],
    ![2,3,2,1,0,1,2,3,4,5,4,3,2,3],
    ![1,2,3,2,1,0,5,4,3,2,3,4,3,2],
    ![2,3,4,3,2,1,0,5,4,3,2,1,2,3],
    ![2,3,2,3,2,1,0,1,2,3,4,5,4,3],
    ![3,2,1,2,3,2,1,0,5,4,3,2,3,4],
    ![2,3,2,3,4,3,2,1,0,5,4,3,2,1],
    ![4,3,2,3,2,3,2,1,0,1,2,3,4,5],
    ![3,4,3,2,1,2,3,2,1,0,5,4,3,2],
    ![2,1,2,3,2,3,4,3,2,1,0,5,4,3],
    ![3,2,3,4,3,2,1,2,3,2,1,0,5,4],
    ![4,3,2,1,2,3,2,3,4,3,2,1,0,5]]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem heawood_checked : Potential heawoodGraph 6 heawoodRows := by
  unfold Potential
  decide +kernel

theorem heawood_upper : c 8 ≤ 7/2 := by
  have h := potential_price (by decide) (by decide : 0 < 8) (by decide)
    (by decide) heawood_checked
  norm_num at h
  linarith

end

end Multiplicidad.KWW
