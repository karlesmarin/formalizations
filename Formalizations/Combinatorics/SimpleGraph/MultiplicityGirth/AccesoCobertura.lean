/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ComprobarRamas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.FilasCubicas

/-!
# Cobertura local de cada vecino posible

La comprobación de una fila debe dar una identificación válida para cada vecino antiguo no descartado y también para una etiqueta nueva si quedan vértices. Este módulo extrae de una fila aceptada el índice de una entrada del nivel siguiente y su permutación. Se permite que varias ramas remitan a la misma entrada. La conclusión no atribuye aún a esa entrada un coste.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Interfaz lógica del recorrido hacia el siguiente nivel. No admite referencias cíclicas entre niveles.

## Main results

* `closeRows_hit`: Una posición no excluida figura en la máscara de cobertura.
* `visit_hit`: Cada vecino posible tiene una identificación comprobada.
* `scan_item`: Una comprobación completa de la tabla cubre cada referencia.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

variable {n t a u v c z count : Nat} {s : Sheet}

def Next (n t a u v : Nat) : Prop :=
  (v < t ∧ u ≠ v ∧ (row a u).testBit v = false ∧ row a u &&& row a v = 0 ∧
    three (row a v) = false) ∨ (v = t ∧ t < n)

theorem closeRows_hit (h : closeRows a u c t = true)
    (lt : v < t) (ne : u ≠ v) (gap : (row a u).testBit v = false)
    (sep : row a u &&& row a v = 0) (deg : three (row a v) = false) :
    c.testBit v = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [closeRows,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt|rfl
    · exact ih h.2 lt
    simpa [ne,gap,sep,deg] using h.1

theorem visit_hit (h : visit n t a u s count z c = true) (next : Next n t a u v) :
    c.testBit v = true ∨
    ∃ i p, used (item s i) = freshSize t v ∧
      equalUpTo (freshSize t v) p (attach a u v) (matrix (item s i)) = true := by
  induction count generalizing z c with
  | zero =>
    rw [visit,Bool.and_eq_true] at h
    left
    rcases next with ⟨lt,ne,gap,sep,deg⟩|⟨rfl,lt⟩
    · exact closeRows_hit h.2 lt ne gap sep deg
    simpa [Nat.ne_of_lt lt] using h.1
  | succ count ih =>
    rw [visit,Bool.and_eq_true] at h
    rcases ih h.2 with m|found
    · rw [Nat.testBit_or,Bool.or_eq_true,bit_one] at m
      rcases m with m|rfl
      · exact Or.inl m
      have q := h.1
      simp only [goodChild,Bool.and_eq_true,beq_iff_eq] at q
      exact Or.inr ⟨_,_,q.1.2,q.2⟩
    exact Or.inr found

theorem scan_item {f : Nat → Bool} (h : scan f s = true) (i : Nat) :
    f (item s i) = true := by
  induction s generalizing i with
  | one z => exact h
  | join l r ih jh =>
    rw [scan,Bool.and_eq_true] at h
    rw [item]
    split
    · exact ih h.1 _
    exact jh h.2 _

end Multiplicidad.TablaCubica
