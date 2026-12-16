/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RaizComun
public import Mathlib.Logic.Equiv.Set

/-!
# Aristas tras identificar una raíz por componente

La aplicación inducida en las aristas es biyectiva sobre las del grafo
proyectado. Cada arista tiene al menos un extremo ajeno a la raíz, que
permite recuperar la componente. En particular no aparecen lazos ni se
fusionan aristas. La prueba de inyectividad solo necesita que en cada
componente se identifique a lo sumo un vértice, por lo que también vale
para una función r que no sea sección.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Conservación del número de aristas en la reducción sistólica.

## Main results

* `fold_inj_edges`: Inyectividad de la identificación en las aristas.
* `join_edges`: Las aristas nuevas son exactamente las imágenes de las antiguas.
* `join_size`: Igualdad de los números de aristas.
-/

@[expose] public section

namespace Multiplicidad.Conexion

open SimpleGraph

variable {V : Type} (G : SimpleGraph V) (r : G.ConnectedComponent → V)

theorem fold_adj_inj {x y z w : V} (a : G.Adj x y) (b : G.Adj z w)
    (ex : foldVertex G r x = foldVertex G r z)
    (ey : foldVertex G r y = foldVertex G r w) : x = z ∧ y = w := by
  by_cases hx : Root G r x
  · have hy : ¬ Root G r y := fun h =>
      a.ne (hx.trans ((congrArg r (ConnectedComponent.sound a.reachable)).trans h.symm))
    have same := fold_nonroot G r hy ey
    subst w
    exact ⟨fold_same_component G r
      (ConnectedComponent.sound (a.reachable.trans b.reachable.symm)) ex,rfl⟩
  · have same := fold_nonroot G r hx ex
    subst z
    exact ⟨rfl,fold_same_component G r
      (ConnectedComponent.sound (a.reachable.symm.trans b.reachable)) ey⟩

theorem fold_inj_edges : Set.InjOn (Sym2.map (foldVertex G r)) G.edgeSet := by
  intro e he f hf eq
  induction e using Sym2.ind with
  | _ x y =>
    induction f using Sym2.ind with
    | _ z w =>
      have a : G.Adj x y := he
      have b : G.Adj z w := hf
      rw [Sym2.map_mk,Sym2.map_mk,Sym2.eq_iff] at eq
      rw [Sym2.eq_iff]
      rcases eq with ⟨ex,ey⟩|⟨ex,ey⟩
      · exact Or.inl (fold_adj_inj G r a b ex ey)
      · exact Or.inr (fold_adj_inj G r a b.symm ex ey)

theorem join_edges :
    (G.map (foldVertex G r)).edgeSet = Sym2.map (foldVertex G r) '' G.edgeSet := by
  apply Set.ext
  intro e
  constructor
  · induction e using Sym2.ind with
    | _ u v =>
      intro h
      obtain ⟨_,x,y,a,hx,hy⟩ := (map_adj' _ _ _ _).mp h
      exact ⟨s(x,y),a,by rw [Sym2.map_mk,hx,hy]⟩
  · rintro ⟨d,h,rfl⟩
    induction d using Sym2.ind with
    | _ x y =>
      have a : G.Adj x y := h
      exact (foldHom G r).map_adj a

theorem join_size : Nat.card (G.map (foldVertex G r)).edgeSet = Nat.card G.edgeSet := by
  rw [join_edges]
  exact (Nat.card_congr (Equiv.Set.imageOfInjOn _ _ (fold_inj_edges G r))).symm

end Multiplicidad.Conexion
