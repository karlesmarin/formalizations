/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AristasRaiz
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CinturaPar
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotaVariable

/-!
# La raíz común no crea ciclos más cortos

Para una selección de aristas del grafo original, la paridad de la
imagen implica su paridad. Se recupera la incidencia directamente fuera
de las raíces y se utiliza la frontera nula de una componente entera
en cada raíz. Esto conserva la cota inferior de cintura del grafo
finito al identificar las raíces, también si es acíclico. No se
supone que los caminos del artículo sobrevivan a la identificación.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Paso de paridad de la reducción a grafos conexos de la proposición sistólica.

## Main results

* `lift_even`: La preimagen de un conjunto par de aristas es par.
* `join_girth`: La cota de cintura sobrevive a la identificación.
-/

@[expose] public section

namespace Multiplicidad.Conexion

open SimpleGraph Multiplicidad.Betti Multiplicidad.Paridad Multiplicidad.Cuota
open scoped ENat Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable (r : G.ConnectedComponent → V)

theorem lift_even (T : Finset (Sym2 V)) (sub : ∀ e ∈ T, e ∈ G.edgeSet)
    (even : EvenEdges (T.image (Sym2.map (foldVertex G r)))) : EvenEdges T := by
  have inj : Set.InjOn (Sym2.map (foldVertex G r)) (↑T : Set (Sym2 V)) :=
    (fold_inj_edges G r).mono (fun e he => sub e he)
  have off (x : V) (hx : ¬ Root G r x) : (∑ e ∈ T, pulse x e) = 0 := by
    have same (y : V) : foldVertex G r x = foldVertex G r y ↔ x = y :=
      ⟨fold_nonroot G r hx,congrArg _⟩
    have h := even (foldVertex G r x)
    rw [Finset.sum_image inj] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro e _
    induction e using Sym2.ind with
    | _ y z =>
      simp only [pulse,Sym2.map_mk,Sym2.mem_iff,same]
  intro x
  by_cases hx : Root G r x
  · let f : V → ZMod 2 := fun y => if G.connectedComponentMk y = G.connectedComponentMk x
      then 1 else 0
    have closed : (∑ y, f y * (∑ e ∈ T, pulse y e)) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have a : G.Adj u v := sub _ he
        have eq : f u = f v := by
          unfold f
          rw [ConnectedComponent.sound a.reachable]
        rw [cut_pair f a.ne,eq,ZModModule.add_self]
    rw [Finset.sum_eq_single x] at closed
    · simpa [f] using closed
    · intro y _ ne
      by_cases hy : Root G r y
      · have diff : G.connectedComponentMk y ≠ G.connectedComponentMk x :=
          fun eq => ne (hy.trans ((congrArg r eq).trans hx.symm))
        simp only [f,ite_eq_right diff,zero_mul]
      · rw [off y hy,mul_zero]
    · simp
  · exact off x hx

theorem join_girth {g : Nat} (gir : (g : ℕ∞) ≤ G.egirth) :
    (g : ℕ∞) ≤ (G.map (foldVertex G r)).egirth := by
  apply (girth_iff _ _).mpr
  intro U sub even ne
  let f := Sym2.map (foldVertex G r)
  let T := (edges G).filter (fun e => f e ∈ U)
  have src : ∀ e ∈ T, e ∈ G.edgeSet := fun _ h => mem_edges.mp (Finset.mem_filter.mp h).1
  have im : T.image f = U := by
    ext d
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp he).2
    · intro h
      have m := sub d h
      rw [join_edges] at m
      obtain ⟨e,he,rfl⟩ := m
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨mem_edges.mpr he,h⟩,rfl⟩
  rw [← im] at even ne ⊢
  rw [Finset.card_image_of_injOn ((fold_inj_edges G r).mono (fun e he => src e he))]
  exact (girth_iff _ _).mp gir T src (lift_even G r T src even)
    (Finset.image_nonempty.mp ne)

end

end Multiplicidad.Conexion
