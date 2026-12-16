/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Montaje18
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OrdenHamilton
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin

/-!
# Una misma unión de dieciocho caminos de Hamilton de orden controlado

Para cada parámetro g se construye un grafo simple finito. Sus vértices
son las etiquetas enumeradas tras las sustituciones y sus aristas son los
pasos de los órdenes construidos, sin orientación. Se exhiben dieciocho
caminos de Hamilton de extremos comunes, distintos por sus conjuntos de
aristas. Se calcula el orden y se dan las dos cotas cuadráticas con error
lineal. Falta en esta fuente el control de la cintura de la unión, condición
adicional necesaria para la cota superior del problema extremal.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Pruebas con SimpleGraph.Walk.IsHamiltonian. Se usa el cálculo del tamaño de la lista de vértices y se transporta la inyectividad al tipo Fin k.

## Main results

* `paths`: Realización de las 18 elecciones mediante caminos de Mathlib.
* `take_paths`: Selección de k caminos distintos, para k ≤ 18.
* `size_bound`: Orden de la unión y error respecto del término cuadrático.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Semilla Multiplicidad.Traza Point SimpleGraph

abbrev Vert (t g : Nat) := Nodes (population t g)
def net (t g : Nat) := unionGraph (population t g) (fun c => order c t g)

theorem finite_net (t g : Nat) : Finite (Vert t g) := by
  let row : List (Vert t g) := (population t g).attach
  let _ : Fintype (Vert t g) := Fintype.ofList row (by intro x; simp [row])
  infer_instance

theorem terminals (t g : Nat) : old 4 ∈ population t g ∧ old 7 ∈ population t g := by
  have sub : ∀ i, i < 16 → old i ∈ population t g := by
    intro i hi
    have m : old i ∈ (List.range 16).map old :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    simp only [population,List.mem_append,m,true_or]
  exact ⟨sub 4 (by decide),sub 7 (by decide)⟩

def startNode (t g : Nat) : Vert t g := ⟨old 4,(terminals t g).1⟩
def endNode (t g : Nat) : Vert t g := ⟨old 7,(terminals t g).2⟩

theorem paths (t g : Nat) :
    ∃ p : Choice → (net t g).Walk (startNode t g) (endNode t g),
      (∀ c, (p c).IsHamiltonian) ∧ Function.Injective (fun c => (p c).edges.toFinset) :=
  realise (population t g) (fun c => order c t g) (population_nodup t g)
    (fun c => perm_population c t g) (startNode t g) (endNode t g)
    (fun c => ⟨(open_path c t g).1,(open_path c t g).2.1⟩) (distinct t g)

theorem take_paths (t g : Nat) {k : Nat} (hk : k ≤ 18) :
    ∃ p : Fin k → (net t g).Walk (startNode t g) (endNode t g),
      (∀ c, (p c).IsHamiltonian) ∧ Function.Injective (fun c => (p c).edges.toFinset) := by
  have count : Fintype.card Choice = 18 := by simp [Choice]
  let f : Fin k → Choice := fun j => (Fintype.equivFinOfCardEq count).symm (Fin.castLE hk j)
  have hi : Function.Injective f := by
    intro x y he
    have h := (Fintype.equivFinOfCardEq count).symm.injective he
    exact Fin.ext (congrArg (@Fin.val 18) h)
  obtain ⟨p,hp,inj⟩ := paths t g
  exact ⟨p ∘ f, fun j => hp (f j), inj.comp hi⟩

theorem size_bound {g : Nat} (hg : 3 ≤ g) :
    let n := Nat.card (Vert ((g+15)/24) g)
    n = Orden.vertices g ∧ 3*g*g ≤ 4*n ∧ 4*n ≤ 3*g*g + 172*g := by
  have size := (order_card _ (population_nodup ((g+15)/24) g)).trans (population_length g)
  dsimp only [Vert]
  rw [size]
  exact ⟨rfl, Orden.order_bounds hg⟩

end Multiplicidad.Montaje
