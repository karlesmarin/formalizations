/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ComprobarCircuitos

/-!
# Unión y controles adversariales de las tablas cúbicas

La unión de dos bloques verificados conserva la aceptación de todos los registros. Se prueban cuatro rechazos concretos en el núcleo: omisión del único vecino nuevo disponible, repetición de una etiqueta en la identificación, recorrido vacío y duplicación del precio solicitado sin añadir recorridos. El cuadrado de prueba permite separar el último fallo de un defecto en el recorrido.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Regresión local de los comprobadores. Las cuatro fallas se controlan en datos mínimos, sin afirmar exhaustividad de ningún orden.

## Main results

* `join_verified`: Unión de dos subtablas comprobadas.
* `lost_branch`: Detecta la omisión de una rama.
* `bad_map`: Detecta una falsa permutación.
* `empty_ring`: Detecta una palabra vacía.
* `too_few`: Detecta una cobertura insuficiente.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

theorem join_verified {f : Nat → Bool} {l r : Sheet} (hl : scan f l = true)
    (hr : scan f r = true) : scan f (.join l r) = true := by
  rw [scan,hl,hr]
  rfl

theorem lost_branch : branch 12 (.one (0x10002 ||| (2 <<< 256))) (0x10 <<< 261) = false := by
  decide +kernel

theorem bad_map : equalUpTo 2 0x11 0x10002 0x10002 = false := by
  decide +kernel

theorem empty_ring : leaf 1 1 (9 <<< 261) = false := by
  decide +kernel

theorem too_few : leaf 2 1 0xc84081240000000000000000000000000000000000000000000000000005000a0005000a = false := by
  decide +kernel

end Multiplicidad.TablaCubica
