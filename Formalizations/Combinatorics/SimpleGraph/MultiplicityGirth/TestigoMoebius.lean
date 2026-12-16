/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PotencialesTabla
public import Mathlib.Data.Fin.VecNotation

/-!
# Testigo sistólico de rango 5 mediante la escalera de Möbius

Se toma el anillo de ocho vértices y se subdivide una vez cada uno de los cuatro peldaños opuestos. Esta subdivisión realiza longitudes uno en el anillo y dos en los peldaños. La tabla consta de 12 vértices y 16 aristas. Los potenciales certifican una cintura de al menos 6 y, por tanto, un precio c_5≤8/3.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Testigo de la sección 2 de Kennard, Wiemeler y Wilking. Los datos se prepararon con NetworkX sobre el anillo y los cuatro peldaños subdivididos y distancias tras suprimir una arista. Lean verifica los saltos enteros de todas las filas por reducción de núcleo, sin confiar en el generador ni en la denominación del grafo.

## Main results

* `mobius_checked`: Verificación de cada salto y de cada arista por el núcleo
* `mobius_upper`: Cota superior del coste mediante el grafo certificado
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Sistole
noncomputable section

def mobiusGraph : Multi (Fin 12) (Fin 16) :=
  ⟨![0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7],
   ![1,7,8,2,9,3,10,4,11,5,8,6,9,7,10,11]⟩

def mobiusRows : Fin 16 → Fin 12 → Nat :=
  ![![0,5,4,3,2,3,2,1,1,4,3,2],
    ![0,1,2,3,2,3,4,5,1,2,3,4],
    ![0,1,2,3,4,3,2,1,5,2,3,2],
    ![1,0,5,4,3,2,3,2,2,1,4,3],
    ![1,0,1,2,3,4,3,2,2,5,2,3],
    ![2,1,0,5,4,3,2,3,3,2,1,4],
    ![2,1,0,1,2,3,4,3,3,2,5,2],
    ![3,2,1,0,5,4,3,2,4,3,2,1],
    ![3,2,1,0,1,2,3,4,2,3,2,5],
    ![2,3,2,1,0,5,4,3,1,4,3,2],
    ![4,3,2,1,0,1,2,3,5,2,3,2],
    ![3,2,3,2,1,0,5,4,2,1,4,3],
    ![3,4,3,2,1,0,1,2,2,5,2,3],
    ![4,3,2,3,2,1,0,5,3,2,1,4],
    ![2,3,4,3,2,1,0,1,3,2,5,2],
    ![1,2,3,4,3,2,1,0,2,3,2,5]]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem mobius_checked : Potential mobiusGraph 6 mobiusRows := by
  unfold Potential
  decide +kernel

theorem mobius_upper : c 5 ≤ 8/3 := by
  have h := potential_price (by decide) (by decide : 0 < 5) (by decide)
    (by decide) mobius_checked
  norm_num at h
  linarith

end

end Multiplicidad.KWW
