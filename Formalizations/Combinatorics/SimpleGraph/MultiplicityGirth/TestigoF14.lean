/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PotencialesTabla
public import Mathlib.Data.Fin.VecNotation

/-!
# Testigo sistólico de rango 7 mediante el grafo F14

Se toma el grafo F14 de la figura 2.4 de Kennard, Wiemeler y Wilking. Se subdividen una vez las dos aristas que unen los dos pares de vértices exteriores al anillo, realizando las longitudes proporcionales a 2, 1 y 1. La tabla consta de 14 vértices y 20 aristas. Los potenciales certifican una cintura de al menos 6 y, por tanto, un precio c_7≤10/3.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Testigo de la sección 2 de Kennard, Wiemeler y Wilking. Los datos se prepararon con NetworkX a partir de las dos parejas del anillo y distancias tras suprimir una arista. Lean verifica los saltos enteros de todas las filas por reducción de núcleo, sin confiar en el generador ni en la denominación del grafo.

## Main results

* `fourteen_checked`: Verificación de cada salto y de cada arista por el núcleo
* `fourteen_upper`: Cota superior del coste mediante el grafo certificado
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Sistole
noncomputable section

def fourteenGraph : Multi (Fin 14) (Fin 20) :=
  ⟨![0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,8,9,10,11],
   ![1,7,8,2,9,3,10,4,11,5,8,6,9,7,10,11,12,13,12,13]⟩

def fourteenRows : Fin 20 → Fin 14 → Nat :=
  ![![0,5,4,3,2,3,2,1,1,4,3,2,2,3],
    ![0,1,2,3,2,3,4,5,1,2,3,4,2,3],
    ![0,1,2,3,4,3,2,1,5,2,3,2,4,3],
    ![1,0,5,4,3,2,3,2,2,1,4,3,3,2],
    ![1,0,1,2,3,4,3,2,2,5,2,3,3,4],
    ![2,1,0,5,4,3,2,3,3,2,1,4,2,3],
    ![2,1,0,1,2,3,4,3,3,2,5,2,4,3],
    ![3,2,1,0,5,4,3,2,4,3,2,1,3,2],
    ![3,2,1,0,1,2,3,4,2,3,2,5,3,4],
    ![2,3,2,1,0,5,4,3,1,4,3,2,2,3],
    ![4,3,2,1,0,1,2,3,5,2,3,2,4,3],
    ![3,2,3,2,1,0,5,4,2,1,4,3,3,2],
    ![3,4,3,2,1,0,1,2,2,5,2,3,3,4],
    ![4,3,2,3,2,1,0,5,3,2,1,4,2,3],
    ![2,3,4,3,2,1,0,1,3,2,5,2,4,3],
    ![1,2,3,4,3,2,1,0,2,3,2,5,3,4],
    ![1,2,3,2,1,2,3,2,0,3,4,3,5,4],
    ![2,1,2,3,2,1,2,3,3,0,3,4,4,5],
    ![3,2,1,2,3,2,1,2,4,3,0,3,5,4],
    ![2,3,2,1,2,3,2,1,3,4,3,0,4,5]]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem fourteen_checked : Potential fourteenGraph 6 fourteenRows := by
  unfold Potential
  decide +kernel

theorem fourteen_upper : c 7 ≤ 10/3 := by
  have h := potential_price (by decide) (by decide : 0 < 7) (by decide)
    (by decide) fourteen_checked
  norm_num at h
  linarith

end

end Multiplicidad.KWW
