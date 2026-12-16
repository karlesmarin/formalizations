/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ComprobarRamas

/-!
# Interpretación de las filas y de las permutaciones de vértices

La máscara de una fila representa vecinos etiquetados de cero a quince. Si las primeras k cifras de una permutación propuesta cubren esos k índices, la extracción de filas representa el cambio de etiquetas de la matriz. La segunda extracción usa una transposición, por lo que invierte el orden de los extremos. Se supone k ≤ 16 al interpretar la matriz permutada.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Interfaz simbólica de la comprobación de ramas por máscaras de bits. No supone correcta ninguna tabla propuesta.

## Main results

* `offered_bit`: Cobertura exacta de las cifras de índice.
* `permute_bit`: Correspondencia de incidencias tras la permutación.
* `attach_bit`: Identificación de las dos nuevas incidencias.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

theorem bit_one (k i : Nat) : (1 <<< k : Nat).testBit i = true ↔ i = k := by
  simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]

theorem mask_bit (k i : Nat) : (mask k).testBit i = true ↔ i < k := by
  simp [mask,Nat.shiftLeft_eq]

theorem row_any (p i j : Nat) :
    (row p i).testBit j = true ↔ p.testBit (16*i+j) = true ∧ j < 16 := by
  unfold row
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true]
  exact and_congr_right (fun _ => mask_bit 16 j)

theorem row_bit (p i : Nat) {j : Nat} (h : j < 16) :
    (row p i).testBit j = p.testBit (16*i+j) := by
  exact Bool.eq_iff_iff.mpr (by rw [row_any,and_iff_left h])

theorem offered_bit (p k i : Nat) :
    (offered p k).testBit i = true ↔ ∃ j < k, atNibble p j = i := by
  induction k with
  | zero => simp [offered]
  | succ k ih =>
    rw [offered,Nat.testBit_or,Bool.or_eq_true,ih,bit_one]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      exact ⟨k,by omega,h.symm⟩
    rintro ⟨j,hj,h⟩
    by_cases hjk : j = k
    · exact Or.inr (by rwa [hjk,eq_comm] at h)
    exact Or.inl ⟨j,by omega,h⟩

theorem permRows_any (p a k i j : Nat) (hj : j < 16) :
    (permRows p a k).testBit (16*i+j) = true ↔
    i < k ∧ a.testBit (16*atNibble p i+j) = true := by
  induction k with
  | zero => simp [permRows]
  | succ k ih =>
    rw [permRows,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,row_any]
    rcases Nat.lt_trichotomy i k with h|h|h
    · have lo : ¬ 16*k ≤ 16*i+j := by omega
      simp [lo,h,show i < k+1 by omega]
    · subst k
      simp [hj,show 16*i+j-16*i = j by omega]
    have hi : ¬ 16*i+j-16*k < 16 := by omega
    simp [hi,show ¬i < k by omega,show ¬i < k+1 by omega]

theorem permRows_bit (p a : Nat) {k i j : Nat} (hi : i < k) (hj : j < 16) :
    (permRows p a k).testBit (16*i+j) = a.testBit (16*atNibble p i+j) := by
  exact Bool.eq_iff_iff.mpr (by rw [permRows_any _ _ _ _ _ hj,and_iff_right hi])

theorem nibble_lt (p i : Nat) : atNibble p i < 16 :=
  Nat.lt_succ_of_le Nat.and_le_right

theorem permute_bit (p a : Nat) {k i j : Nat} (hk : k ≤ 16) (hi : i < k) (hj : j < k) :
    (permute k p a).testBit (16*i+j) = a.testBit (16*atNibble p j+atNibble p i) := by
  rw [permute,permRows_bit _ _ hi (by omega),transpose_bit _ (nibble_lt _ _) (by omega),
    permRows_bit _ _ hj (nibble_lt _ _)]

theorem attach_bit (a u v : Nat) {i j : Nat} (hu : u < 16) (hv : v < 16) (hj : j < 16) :
    (attach a u v).testBit (16*i+j) = true ↔
      a.testBit (16*i+j) = true ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  simp only [attach,Nat.testBit_or,Bool.or_eq_true,bit_one]
  rw [or_assoc]
  apply or_congr_right
  omega

end Multiplicidad.TablaCubica
