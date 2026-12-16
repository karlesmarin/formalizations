/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotaVariable

/-!
# Desdoblamiento de vértices sin identificar aristas

Para cualquier elección de una etiqueta binaria por incidencia
de un grafo simple, se construye un nuevo grafo en pares de vértice
y etiqueta. La proyección al grafo original conserva todas las
aristas y es inyectiva sobre ellas. No hace falta que los dos
puertos de cada vértice tengan el mismo grado.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primer paso de la proyección de los círculos de incidencias del artículo.

## Main results

* `projection_inj`: Aristas distintas permanecen distintas al proyectar.
* `projected_edges`: Cada arista original procede del desdoblamiento.
* `split_size`: El número de aristas se conserva.
-/

@[expose] public section

namespace Multiplicidad.Puertos

open SimpleGraph Multiplicidad.Cuota
open scoped Classical

variable {V : Type}

abbrev Tag (V : Type) := V → Sym2 V → Bool

def splitGraph (H : SimpleGraph V) (t : Tag V) : SimpleGraph (V × Bool) where
  Adj x y := H.Adj x.1 y.1 ∧ t x.1 s(x.1,y.1) = x.2 ∧ t y.1 s(x.1,y.1) = y.2
  symm := by
    constructor
    intro x y h
    rw [Sym2.eq_swap]
    exact ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := by
    refine ⟨?_⟩
    exact fun x h => h.1.ne rfl

abbrev project (V : Type) : Sym2 (V × Bool) → Sym2 V := Sym2.map Prod.fst

variable {H : SimpleGraph V} {t : Tag V}

theorem projected {e : Sym2 (V × Bool)} (h : e ∈ (splitGraph H t).edgeSet) :
    project V e ∈ H.edgeSet := by
  induction e using Sym2.ind with
  | _ x y => exact h.1

theorem lift_edge (t : Tag V) {u v : V} (h : H.Adj u v) :
    (splitGraph H t).Adj (u,t u s(u,v)) (v,t v s(u,v)) := ⟨h,rfl,rfl⟩

theorem determine {x y z w : V × Bool} (a : (splitGraph H t).Adj x y)
    (b : (splitGraph H t).Adj z w) (u : x.1 = z.1) (v : y.1 = w.1) : x = z ∧ y = w := by
  obtain ⟨_,i,j⟩ := a
  obtain ⟨_,k,l⟩ := b
  rw [u,v] at i j
  exact ⟨Prod.ext u (i.symm.trans k),Prod.ext v (j.symm.trans l)⟩

theorem projection_inj (H : SimpleGraph V) (t : Tag V) :
    Set.InjOn (project V) (splitGraph H t).edgeSet := by
  intro e he f hf eq
  induction e using Sym2.ind with
  | _ x y =>
    induction f using Sym2.ind with
    | _ z w =>
      change s(x.1,y.1) = s(z.1,w.1) at eq
      change (splitGraph H t).Adj z w at hf
      rcases Sym2.eq_iff.mp eq with ⟨u,v⟩|⟨u,v⟩
      · exact Sym2.eq_iff.mpr (Or.inl (determine he hf u v))
      · exact Sym2.eq_iff.mpr (Or.inr (determine he hf.symm u v))

variable [Fintype V] [DecidableEq V]

theorem projected_edges (H : SimpleGraph V) (t : Tag V) :
    (edges (splitGraph H t)).image (project V) = edges H := by
  ext e
  rw [Finset.mem_image,mem_edges]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact projected (mem_edges.mp hf)
  · induction e using Sym2.ind with
    | _ u v =>
      intro e
      exact ⟨s((u,t u s(u,v)), (v,t v s(u,v))),
        mem_edges.mpr (lift_edge t (show H.Adj u v from e)),rfl⟩

theorem split_size (H : SimpleGraph V) (t : Tag V) :
    Nat.card (splitGraph H t).edgeSet = Nat.card H.edgeSet := by
  rw [← size,← size,← projected_edges H t]
  exact (Finset.card_image_of_injOn (fun _ he _ hf =>
    projection_inj H t (mem_edges.mp he) (mem_edges.mp hf))).symm

end Multiplicidad.Puertos
