/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ProyectarPuertos

/-!
# Las desigualdades de separación entre dos puertos desdoblados

Para un grafo de cintura al menos g, toda traza en el grafo
desdoblado entre los dos puertos de un vértice cuesta al menos g.
Para dos vértices distintos, dos trazas que conecten sus dos pares
de puertos cuestan en total al menos g. Aunque la proyección colapsa
los extremos, no cancela todas las aristas porque las fronteras de
las trazas son distintas antes de proyectar. Los costes se expresan
en octavos de arista.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Casos de las dos desigualdades del artículo en que sólo intervienen enlaces nulos.

## Main results

* `distinct_ports`: El viaje entre puertos distintos de un vértice cuesta al menos g.
* `two_ports`: Las dos conexiones entre pares de puertos distintos cuestan al menos g en total.
-/

@[expose] public section

namespace Multiplicidad.Puertos

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Betti
open scoped ENat Classical symmDiff

variable {V : Type} [DecidableEq V] [Fintype V] {H : SimpleGraph V} {t : Tag V}
variable {g k l : Nat} {x y : V} {i j : Bool}

theorem distinct_ports (gir : (g : ℕ∞) ≤ H.egirth)
    (r : Reach (splitGraph H t) (x,i) (x,!i) k) : 8*g ≤ k := by
  obtain ⟨A,p,b⟩ := r
  have nz : A.Nonempty := by
    by_contra miss
    have d := p.2 (x,i)
    rw [Finset.not_nonempty_iff_eq_empty.mp miss] at d
    cases i <;> simp [point] at d
  exact (Nat.mul_le_mul_left 8 (project_cost (u := (x,i)) (v := (x,!i)) gir rfl p nz)).trans b

theorem two_ports (gir : (g : ℕ∞) ≤ H.egirth) (ne : x ≠ y)
    (r : Reach (splitGraph H t) (x,i) (y,j) k)
    (s : Reach (splitGraph H t) (x,!i) (y,!j) l) : 8*g ≤ k+l := by
  obtain ⟨A,p,a⟩ := r
  obtain ⟨B,q,b⟩ := s
  have neq : A ≠ B := by
    intro eq
    subst B
    have v := (p.2 (x,i)).symm.trans (q.2 (x,i))
    cases i <;> simp [point,ne] at v
  have same_image : A.image (project V) ≠ B.image (project V) := by
    intro eq
    apply neq
    ext e
    constructor
    · intro he
      have h := Finset.mem_image_of_mem (project V) he
      rw [eq] at h
      obtain ⟨f,hf,ef⟩ := Finset.mem_image.mp h
      exact (projection_inj H t (q.1 _ hf) (p.1 _ he) ef) ▸ hf
    · intro he
      have h := Finset.mem_image_of_mem (project V) he
      rw [← eq] at h
      obtain ⟨f,hf,ef⟩ := Finset.mem_image.mp h
      exact (projection_inj H t (p.1 _ hf) (q.1 _ he) ef) ▸ hf
  have nz : (A.image (project V) ∆ B.image (project V)).Nonempty := by
    by_contra miss
    apply same_image
    ext e
    have notin : e ∉ A.image (project V) ∆ B.image (project V) := fun h => miss ⟨e,h⟩
    rw [Finset.mem_symmDiff] at notin
    tauto
  have h := closed_cost gir ((project_trace p).join (project_trace q).symm) nz
  have bound : g ≤ A.card+B.card := h.trans ((diff_size _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  omega

end Multiplicidad.Puertos
