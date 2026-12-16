/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.FamiliasPlenas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TablaMascaras

/-!
# Completitud de la lista de restricciones para el cubo de cinco bits

Para cada par de una paridad binaria y una forma ternaria se verifica
que todos los índices están permitidos, la máscara de coincidencia es
imposible para una familia plena de dieciséis puntos, o la celda figura
en la tabla aceptada. Se cubren los 32×243 pares. Ningún descarte depende
de la confianza en el generador de datos. Se produce un único índice
simultáneo para todas las coincidencias que puedan darse en la familia.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Completitud de la tabla de 360 celdas que alimenta la cobertura doble.

## Main results

* `all_pairs`: Cada par de formas queda justificado por la exclusión o por la tabla.
* `active_allowed`: El índice común sirve para todas las formas activas.
-/

@[expose] public section

namespace Multiplicidad.Mascaras

def allowed (a : Fin 32) := chunk32 0x44298417416201212085041d583325218410180f4b32b1695219547971925552a10488524b2eb2583aa58cf619a60d0a8e159826bb029978169549ffffffff04244802c44d6923a820c9e4c695c1632886787084246273b8909856ffffffff80ea88aad7494e2a83b0c4c6ffffffff8186564affffffffffffffffffffffff a.val

def pairCheck (a : Fin 32) (c : Fin 243) : Bool :=
  (allowed a == 4294967295) || blocked (matchMask a c) ||
  tail1.contains (matchMask a c,allowed a)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def blockIndex (t : Nat) (i : Fin 4) : Fin 32 :=
  ⟨(4*t+i.val)%32,Nat.mod_lt _ (by decide)⟩

theorem block0 (i : Fin 4) (c : Fin 243) : pairCheck (blockIndex 0 i) c = true := by
  revert i c
  decide +kernel

theorem block1 (i : Fin 4) (c : Fin 243) : pairCheck (blockIndex 1 i) c = true := by
  revert i c
  decide +kernel

theorem block2 (i : Fin 4) (c : Fin 243) : pairCheck (blockIndex 2 i) c = true := by
  revert i c
  decide +kernel

theorem block3 (i : Fin 4) (c : Fin 243) : pairCheck (blockIndex 3 i) c = true := by
  revert i c
  decide +kernel

theorem block4 (i : Fin 4) (c : Fin 243) : pairCheck (blockIndex 4 i) c = true := by
  revert i c
  decide +kernel

theorem block5 (i : Fin 4) (c : Fin 243) : pairCheck (blockIndex 5 i) c = true := by
  revert i c
  decide +kernel

theorem block6 (i : Fin 4) (c : Fin 243) : pairCheck (blockIndex 6 i) c = true := by
  revert i c
  decide +kernel

theorem block7 (i : Fin 4) (c : Fin 243) : pairCheck (blockIndex 7 i) c = true := by
  revert i c
  decide +kernel

theorem all_pairs (a : Fin 32) (c : Fin 243) : pairCheck a c = true := by
  let i : Fin 4 := ⟨a.val%4,Nat.mod_lt _ (by decide)⟩
  have eq : a = blockIndex (a.val/4) i := by
    apply Fin.ext
    change a.val = (4*(a.val/4) + a.val%4)%32
    omega
  have h (t : Nat) (ht : t < 8) : pairCheck (blockIndex t i) c = true := by
    match t with
    | 0 => exact block0 i c
    | 1 => exact block1 i c
    | 2 => exact block2 i c
    | 3 => exact block3 i c
    | 4 => exact block4 i c
    | 5 => exact block5 i c
    | 6 => exact block6 i c
    | 7 => exact block7 i c
    | n+8 => omega
  exact eq.symm ▸ h (a.val/4) (by omega)

theorem active_allowed {S : Finset (Fin 32)} (card : 16 ≤ S.card) (full : Full S) :
    ∃ i : Fin 32, ∀ (a : Fin 32) (c : Fin 243),
      (∀ x ∈ S, binary x a = ternary x c) → (allowed a).testBit i.val = true := by
  obtain ⟨i,hi⟩ := table_index card
  refine ⟨i,fun a c same => ?_⟩
  have live : Inside S (matchMask a c) := fun x hx => match_mem (same x hx)
  have ok := all_pairs a c
  rw [pairCheck,unblocked card full live,Bool.or_false,Bool.or_eq_true] at ok
  rcases ok with yes|yes
  · rw [beq_iff_eq.mp yes]
    exact inside_all {i} i (by simp)
  · exact hi _ (List.contains_iff_mem.mp yes) live

end Multiplicidad.Mascaras
