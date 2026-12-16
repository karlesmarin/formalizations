/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Tapa18
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Margen18

/-!
# Cintura exacta de la unión de dieciocho caminos

La cadena R₀ L₀, la tapa larga y L₁ se levanta al tipo de vértices
de la unión efectiva. Es un camino simple distinto de la arista R₀ L₁.
Ambos producen un ciclo de longitud a lo sumo u+2, para u ≥ 3 y cualquier t.
Los cortes anteriores prueban la desigualdad contraria cuando u ≤ 4(6t+2).
En particular, la construcción reducida para g ≥ 5 tiene cintura g.
La afirmación se refiere al grafo unión completo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cierre del margen de dos mediante la primera tapa de la semilla. No se afirma minimalidad del orden de la construcción.

## Main results

* `egirth_seen`: Una cadena sin repeticiones con cierre visible acota la cintura de la unión.
* `cap_upper`: La primera tapa da una cota superior u+2.
* `girth_net_eq`: Cintura exacta para 3 ≤ u ≤ 4(6t+2).
* `girth_reduced`: Cintura exactamente g usando u=g−2 para g≥5.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open SimpleGraph Multiplicidad.Traza Point
open scoped ENat

variable {t u : Nat}

theorem seen_mem {x y : Point} (h : seen t u x y) :
    x ∈ population t u ∧ y ∈ population t u := by
  obtain ⟨c,hc⟩ := h
  exact ⟨(perm_population c t u).mem_iff.mp (used_mem hc).1,
    (perm_population c t u).mem_iff.mp (used_mem hc).2⟩

theorem seen_adj (x y : Vert t u) (h : seen t u x.val y.val) : (net t u).Adj x y := by
  refine ⟨?_,Or.inl h⟩
  intro eq
  subst y
  obtain ⟨c,hc⟩ := h
  exact use_self _ (open_path c t u).2.2 _ hc

theorem members_of_seen {x : Point} {xs : List Point} (h : (x::xs).IsChain (seen t u))
    (hx : x ∈ population t u) : ∀ z ∈ x::xs, z ∈ population t u := by
  induction xs generalizing x with
  | nil => simpa
  | cons y ys ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|rest
    · exact hx
    · exact ih h.of_cons (seen_mem h.rel).2 z rest

theorem egirth_seen {r : List Point} {x y : Point} (hn : r.Nodup)
    (hlen : 3 ≤ r.length) (h : r.IsChain (seen t u)) (first : r.head? = some x)
    (last : r.getLast? = some y) (closing : seen t u x y) :
    (net t u).egirth ≤ (r.length : ℕ∞) := by
  have all : ∀ z ∈ r, z ∈ population t u := by
    obtain ⟨zs,eq⟩ := List.head?_eq_some_iff.mp first
    rw [eq] at h ⊢
    exact members_of_seen h (seen_mem closing).1
  let row : List (Vert t u) := r.attachWith (· ∈ population t u) all
  have proj : row.map Subtype.val = r := List.attachWith_map_subtype_val _
  have len : row.length = r.length := by simpa using congrArg List.length proj
  have nd : row.Nodup := List.Nodup.of_map Subtype.val (by rw [proj]; exact hn)
  have ne : row ≠ [] := by intro hl; simp [hl] at len; omega
  have chain : row.IsChain (net t u).Adj := by
    rw [← proj] at h
    exact List.isChain_of_isChain_map Subtype.val seen_adj h
  rw [← proj, List.head?_map,List.head?_eq_some_head ne,Option.map_some] at first
  rw [← proj, List.getLast?_map,List.getLast?_eq_some_getLast ne,Option.map_some] at last
  have edge : (net t u).Adj (row.head ne) (row.getLast ne) := by
    apply seen_adj
    rw [Option.some.inj first,Option.some.inj last]
    exact closing
  let p := Walk.ofSupport row ne chain
  let q := Walk.cons edge Walk.nil
  have hp : p.IsPath := by
    apply Walk.IsPath.mk'
    unfold p
    rw [Walk.support_ofSupport]
    exact nd
  have hq : q.IsPath := by simp [q,Walk.isPath_def,edge.ne]
  have lp : p.length = r.length - 1 := (Walk.length_ofSupport ne chain).trans (by rw [len])
  have lq : q.length = 1 := rfl
  have diff : p ≠ q := by intro eq; rw [eq] at lp; omega
  obtain ⟨_,_,_,c,hc,small⟩ := hp.exists_isCycle_length_le_add_of_ne hq diff
  exact hc.egirth_le_length.trans (ENat.natCast_le_natCast.mpr (by omega))

theorem cap_nodup (t u : Nat) : (capRow t u).Nodup := by
  have good := List.nodup_append_comm (l₁ := cable u (.cap 0 false))
    (l₂ := [label 0 t (.left false 1)])
  have cableOk : (cable u (.cap 0 false) ++ [label 0 t (.left false 1)]).Nodup := by
    rw [good,List.singleton_append,List.nodup_cons]
    exact ⟨by simp [label,cable],clear_cable _ _⟩
  rw [capRow,List.nodup_cons,List.nodup_cons]
  refine ⟨?_,?_,cableOk⟩
  · simp [label,cable]
    split_ifs <;> simp
  · simp [label,cable]

theorem cap_upper (t : Nat) (hu : 3 ≤ u) : (net t u).egirth ≤ ((u+2 : Nat) : ℕ∞) := by
  have len : (capRow t u).length = u+2 := by simp [capRow,cable,slots]; omega
  rw [← len]
  exact egirth_seen (cap_nodup t u) (by omega) (cap_edges t u).1 rfl
    (by
      change ((label 0 t (.right false 0) :: label 0 t (.left false 0) ::
        cable u (.cap 0 false)) ++ [label 0 t (.left false 1)]).getLast? = _
      rw [List.getLast?_append]
      rfl) (cap_edges t u).2

theorem girth_net_eq (hu : 3 ≤ u) (lo : u ≤ 4*(6*t+2)) :
    (net t u).egirth = ((u+2 : Nat) : ℕ∞) :=
  le_antisymm (cap_upper t hu) (girth_net_plus_two hu lo)

theorem girth_reduced {g : Nat} (hg : 5 ≤ g) :
    (net ((g-2+15)/24) (g-2)).egirth = (g : ℕ∞) := by
  rw [girth_net_eq (by omega) (by omega),Nat.sub_add_cancel (by omega : 2 ≤ g)]

end Multiplicidad.Montaje
