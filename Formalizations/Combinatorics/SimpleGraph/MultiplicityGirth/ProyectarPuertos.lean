/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DesdoblarPuertos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SeparacionTramos

/-!
# Proyección de trazas y conservación de la cota de cintura

La frontera de una traza en el grafo de puertos se proyecta
sumando módulo dos las incidencias de las dos copias de cada
vértice. Como la proyección es inyectiva en aristas, la traza
proyectada conserva sus contribuciones. En particular la cintura
del desdoblamiento no disminuye. No se presupone que los puertos
de un mismo vértice estén en la misma componente.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Justificación de la proyección en las dos desigualdades del artículo.

## Main results

* `project_trace`: La proyección conserva la frontera de una traza.
* `project_cost`: Una traza no vacía entre copias del mismo vértice cuesta al menos g.
* `split_girth`: La cota de cintura se conserva en el grafo de puertos.
-/

@[expose] public section

namespace Multiplicidad.Puertos

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Betti Multiplicidad.Paridad
open scoped ENat Classical symmDiff

variable {V : Type} [DecidableEq V] {H : SimpleGraph V} {t : Tag V}
variable {u v : V × Bool} {A : Finset (Sym2 (V × Bool))} {g k : Nat}

theorem point_project (x : V) (u : V × Bool) :
    point x u.1 = point (x,false) u + point (x,true) u := by
  rcases u with ⟨y,_|_⟩ <;> simp [point]

theorem pulse_project (x : V) {e : Sym2 (V × Bool)} (he : e ∈ (splitGraph H t).edgeSet) :
    pulse x (project V e) = pulse (x,false) e + pulse (x,true) e := by
  induction e using Sym2.ind with
  | _ u v =>
    change (splitGraph H t).Adj u v at he
    change pulse x s(u.1,v.1) = _
    rw [pulse_pair _ he.1.ne,pulse_pair _ he.ne,pulse_pair _ he.ne,
      point_project,point_project x v]
    ac_rfl

theorem project_trace (h : Trace (splitGraph H t) u v A) :
    Trace H u.1 v.1 (A.image (project V)) := by
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact projected (h.1 _ hf)
  intro x
  have inj := (projection_inj H t).mono (show (↑A : Set _) ⊆ (splitGraph H t).edgeSet from
    fun _ he => h.1 _ he)
  rw [Finset.sum_image inj,Finset.sum_congr rfl (fun e he => pulse_project x (h.1 e he)),
    Finset.sum_add_distrib,h.2,h.2,point_project,point_project x v]
  ac_rfl

theorem project_reach (h : Reach (splitGraph H t) u v k) : Reach H u.1 v.1 k := by
  obtain ⟨A,p,d⟩ := h
  exact ⟨_,project_trace p,(Nat.mul_le_mul_left 8 Finset.card_image_le).trans d⟩

variable [Fintype V]

theorem project_cost (gir : (g : ℕ∞) ≤ H.egirth) (eq : u.1 = v.1)
    (h : Trace (splitGraph H t) u v A) (nz : A.Nonempty) : g ≤ A.card := by
  have p := project_trace h
  rw [eq] at p
  exact (closed_cost gir p (nz.image _)).trans Finset.card_image_le

theorem split_girth (t : Tag V) (gir : (g : ℕ∞) ≤ H.egirth) :
    (g : ℕ∞) ≤ (splitGraph H t).egirth := by
  apply (girth_iff _ _).mpr
  intro T sub even nz
  obtain ⟨e,he⟩ := nz
  induction e using Sym2.ind with
  | _ a b =>
    have cl : Trace (splitGraph H t) a a T :=
      ⟨sub,fun x => (even x).trans (ZModModule.add_self _).symm⟩
    exact project_cost gir rfl cl ⟨_,he⟩

end Multiplicidad.Puertos
