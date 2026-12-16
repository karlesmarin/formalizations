/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CentrosSoporte
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RayosArista

/-!
# Tamaño y separación de bolas de vértices

En un grafo sin puentes y de cintura al menos g, desde cada vértice
del soporte se recorren h pasos en ambos sentidos por el mismo ciclo.
Cuando 2h < g se obtienen 2h+1 vértices distintos del soporte. Las bolas
correspondientes a centros separados por más de 2h son disjuntas. Esto
acota el número de centros aun cuando el grafo sea disconexo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Estimación de volumen para la cota del rango variable, con extremos y grados arbitrarios.

## Main results

* `ball_vertices`: Inyección de 2h+1 vértices próximos a un centro.
* `center_capacity`: El producto del número de centros por 2h+1 cabe en el soporte.
-/

@[expose] public section

namespace Multiplicidad.Dispersion

open SimpleGraph Multiplicidad.Tramos
open scoped ENat Classical

variable {V : Type} {H : SimpleGraph V} {g h : Nat}

theorem ball_vertices (freeEdges : Bridgeless H) (hg : (g : ℕ∞) ≤ H.egirth)
    (small : 2*h < g) (x : H.support) :
    ∃ f : Fin (2*h+1) → H.support, Function.Injective f ∧ ∀ i, Close H h x (f i) := by
  obtain ⟨p,hp,len⟩ := cycle_at_vertex freeEdges hg x.property
  let k (i : Fin (2*h+1)) := if i.val ≤ h then i.val else p.length - (i.val-h)
  have bound (i : Fin (2*h+1)) : k i < p.length := by
    unfold k
    split <;> omega
  let f (i : Fin (2*h+1)) : H.support :=
    ⟨p.getVert (k i),(p.adj_getVert_succ (bound i)).mem_support_left⟩
  refine ⟨f,?_,?_⟩
  · intro i j eq
    have e : k i = k j := hp.getVert_injOn'
      (show k i ≤ p.length-1 by have := bound i; omega)
      (show k j ≤ p.length-1 by have := bound j; omega) (congrArg Subtype.val eq)
    apply Fin.ext
    unfold k at e
    split_ifs at e <;> omega
  · intro i
    change ∃ w : H.Walk x.val (p.getVert (k i)), w.length ≤ h
    unfold k
    by_cases hk : i.val ≤ h
    · rw [ite_eq_left hk]
      exact ⟨p.take i.val,by rw [Walk.take_length]; exact inf_le_of_left_le hk⟩
    · rw [ite_eq_right hk,← Walk.getVert_reverse]
      exact ⟨p.reverse.take (i.val-h),by rw [Walk.take_length]; exact inf_le_of_left_le (by omega)⟩

theorem center_capacity [Fintype V] (freeEdges : Bridgeless H) (hg : (g : ℕ∞) ≤ H.egirth)
    (small : 2*h < g) (C : Finset H.support)
    (sep : ∀ a ∈ C, ∀ b ∈ C, Close H (2*h) a b → a = b) :
    C.card * (2*h+1) ≤ Nat.card H.support := by
  choose f inj near using fun a : C => ball_vertices freeEdges hg small a.val
  let send (p : C × Fin (2*h+1)) := f p.1 p.2
  have one : Function.Injective send := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    change f a i = f b j at eq
    have aa := near a i
    rw [eq] at aa
    have cl := aa.combine (near b j).symm
    rw [← two_mul] at cl
    have same : a = b := Subtype.ext (sep _ a.property _ b.property cl)
    subst b
    rw [inj a eq]
  have count := Fintype.card_le_of_injective send one
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at count
  rw [Nat.card_eq_fintype_card]
  exact count

end Multiplicidad.Dispersion
