/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PotencialesTabla
public import Mathlib.Data.Fin.VecNotation

/-!
# Testigo sistólico de rango 6 mediante el grafo de Petersen

Se toma el grafo de Petersen con longitudes unitarias, formado por el pentágono, el pentagrama y cinco radios. La tabla consta de 10 vértices y 15 aristas. Los potenciales certifican una cintura de al menos 5 y, por tanto, un precio c_6≤3.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Testigo de la sección 2 de Kennard, Wiemeler y Wilking. Los datos se prepararon con excovery.ciclos_digrafo.grafos y distancias tras suprimir una arista. Lean verifica los saltos enteros de todas las filas por reducción de núcleo, sin confiar en el generador ni en la denominación del grafo.

## Main results

* `petersen_checked`: Verificación de cada salto y de cada arista por el núcleo
* `petersen_upper`: Cota superior del coste mediante el grafo certificado
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Sistole
noncomputable section

def petersenGraph : Multi (Fin 10) (Fin 15) :=
  ⟨![0,0,0,1,1,2,2,3,3,4,5,5,6,6,7],
   ![1,4,5,2,6,3,7,4,8,9,7,8,8,9,9]⟩

def petersenRows : Fin 15 → Fin 10 → Nat :=
  ![![0,4,3,2,1,1,3,2,2,2],
    ![0,1,2,3,4,1,2,2,2,3],
    ![0,1,2,2,1,4,2,3,3,2],
    ![1,0,4,3,2,2,1,3,2,2],
    ![1,0,1,2,2,2,4,2,3,3],
    ![2,1,0,4,3,2,2,1,3,2],
    ![2,1,0,1,2,3,2,4,2,3],
    ![3,2,1,0,4,2,2,2,1,3],
    ![2,2,1,0,1,3,3,2,4,2],
    ![1,2,2,1,0,2,3,3,2,4],
    ![1,2,3,2,2,0,2,4,1,3],
    ![1,2,2,3,2,0,3,1,4,2],
    ![2,1,2,3,2,3,0,2,4,1],
    ![2,1,2,2,3,2,0,3,1,4],
    ![2,2,1,2,3,1,3,0,2,4]]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem petersen_checked : Potential petersenGraph 5 petersenRows := by
  unfold Potential
  decide +kernel

theorem petersen_upper : c 6 ≤ 3 := by
  have h := potential_price (by decide) (by decide : 0 < 6) (by decide)
    (by decide) petersen_checked
  norm_num at h
  linarith

end

end Multiplicidad.KWW
