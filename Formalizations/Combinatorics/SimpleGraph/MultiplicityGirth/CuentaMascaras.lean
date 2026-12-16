/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

/-!
# Recuento exacto de conjuntos de cinco bits

Una máscara natural representa los índices menores que 32 en que su
bit es uno. Se demuestra la población de sus primeros 32 bits a partir de
cuatro bloques de ocho. La tabla de 256 resultados se comprueba por
reducción del núcleo contra la suma de indicadores. No se restringen los
bits superiores de la máscara y no se usa un evaluador externo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primer módulo de la comprobación finita de rango cinco. La tabla empaquetada guarda la población de cada byte en cuatro bits.

## Main results

* `byte_formula`: Comprobación de las 256 lecturas posibles de un byte.
* `population_sum`: La población es la suma de los 32 indicadores.
* `population_bound`: Cota para el tamaño de cualquier familia de índices contenida en la máscara.
-/

@[expose] public section

namespace Multiplicidad.Mascaras

def hit (m i : Nat) : Nat := if m.testBit i then 1 else 0

def byteCount (m : Nat) : Nat :=
  (95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224 >>> ((m%256)*4)) % 16

def population (m : Nat) : Nat :=
  byteCount m + byteCount (m >>> 8) + byteCount (m >>> 16) + byteCount (m >>> 24)

set_option maxHeartbeats 1500000 in
theorem byte_formula (u : Fin 256) : byteCount u.val =
    hit u.val 0 + hit u.val 1 + hit u.val 2 + hit u.val 3 + hit u.val 4 + hit u.val 5 + hit u.val 6 + hit u.val 7 := by
  revert u
  decide +kernel

theorem byte_window (m k : Nat) :
    byteCount (m >>> k) = ∑ j ∈ Finset.range 8, hit m (k+j) := by
  let u : Fin 256 := ⟨(m >>> k)%256,Nat.mod_lt _ (by decide)⟩
  have eq (j : Nat) (hj : j < 8) : hit u.val j = hit m (k+j) := by
    change hit ((m >>> k)%2^8) j = _
    simp only [hit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hj,decide_true,
      Bool.true_and]
  have hc : byteCount (m >>> k) = byteCount u.val := by
    simp only [byteCount,u,Nat.mod_mod]
  rw [hc,byte_formula,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),eq 4 (by decide),eq 5 (by decide),eq 6 (by decide),eq 7 (by decide)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]

theorem population_sum (m : Nat) :
    population m = ∑ i ∈ Finset.range 32, hit m i := by
  unfold population
  rw [byte_window,byte_window,byte_window,show 32=24+8 from rfl,Finset.sum_range_add,
    show 24=16+8 from rfl,Finset.sum_range_add,show 16=8+8 from rfl,Finset.sum_range_add]
  have h := byte_window m 0
  simp only [Nat.shiftRight_zero,Nat.zero_add] at h
  rw [h]

def Inside (S : Finset (Fin 32)) (m : Nat) : Prop :=
  ∀ x ∈ S, m.testBit x.val = true

theorem population_bound {S : Finset (Fin 32)} {m : Nat} (h : Inside S m) :
    S.card ≤ population m := by
  let T := S.image Fin.val
  have sub : T ⊆ Finset.range 32 := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr x.isLt
  have eq : ∑ i ∈ T, hit m i = S.card := by
    unfold T
    rw [Finset.sum_image Fin.val_injective.injOn]
    have same : ∑ x ∈ S, hit m x.val = ∑ _x ∈ S, (1 : Nat) :=
      Finset.sum_congr rfl (fun x hx => by simp [hit,h x hx])
    simpa using same
  rw [← eq,population_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

end Multiplicidad.Mascaras
