/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PeriodoNucleos
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# Denominador común para una familia finita de precios escalados

Se parte de una familia finita no vacía de núcleos con un óptimo
entero escalado en cada uno. Se demuestra que basta un único denominador
para todos, que se alcanza el menor de los costes reescalados y que
cada núcleo empatado lo alcanza en ese denominador. De ahí se deduce
la periodicidad del modelo finito. No se presupone que los denominadores
sean iguales ni que el mínimo sea único. La existencia de los óptimos
individuales y la representación de grafos quedan separadas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Paso de los óptimos escalados por núcleo al denominador y a la sucesión periódica del artículo.

## Main results

* `common_scale`: Existencia de una escala para los óptimos de todos los núcleos.
* `common_prices`: Precios compatibles incluso en caso de empate.
* `period_of_optimal`: Periodicidad bajo la sola hipótesis de óptimos escalados individuales.
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open scoped Classical

variable {E : Type} [Fintype E] {A : Core E} {x : E → Nat} {q p : Nat}

theorem scale_optimal (hx : Optimal A q x) (hp : 0 < p) (dv : q ∣ p) :
    ∃ y, Optimal A p y := by
  obtain ⟨k,rfl⟩ := dv
  refine ⟨fun e => x e*k,hp,fits_scale hx.2.1 k,?_⟩
  intro d y hy
  unfold cost
  rw [← Finset.sum_mul,Nat.mul_right_comm,Nat.mul_right_comm q k]
  exact Nat.mul_le_mul_right k (hx.2.2 _ _ hy)

variable {ι : Type} [Fintype ι] {F : ι → Type} [∀ i, Fintype (F i)]
variable (K : ∀ i, Core (F i))

theorem common_scale (opt : ∀ i, ∃ d w, Optimal (K i) d w) :
    ∃ p, 0 < p ∧ ∀ i, ∃ y, Optimal (K i) p y := by
  let q i := (opt i).choose
  have h (i) : ∃ w, Optimal (K i) (q i) w := (opt i).choose_spec
  let p := ∏ i, q i
  have pos : 0 < p := Finset.prod_pos (fun i _ => (h i).choose_spec.1)
  exact ⟨p,pos,fun i => scale_optimal (h i).choose_spec pos
    (Finset.dvd_prod_of_mem q (Finset.mem_univ i))⟩

variable [Nonempty ι]

theorem common_prices (opt : ∀ i, ∃ d w, Optimal (K i) d w) :
    ∃ p s, Nonempty (Prices K p s) := by
  obtain ⟨p,hp,h⟩ := common_scale K opt
  let y (i) := (h i).choose
  let c i := cost (y i)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  have le (i) : c j ≤ c i := hj i (Finset.mem_univ i)
  refine ⟨p,c j,⟨⟨fun _ => p,y,hp,fun i => (h i).choose_spec,?_,?_,?_⟩⟩⟩
  · intro i
    rw [Nat.mul_comm (c j)]
    exact Nat.mul_le_mul_left p (le i)
  · exact ⟨j,Nat.mul_comm _ _⟩
  · intro i hi
    rw [Nat.mul_comm (c j)] at hi
    exact ⟨y i,(h i).choose_spec.2.1,Nat.eq_of_mul_eq_mul_left hp hi.symm⟩

theorem period_of_optimal (opt : ∀ i, ∃ d w, Optimal (K i) d w) :
    ∃ p s, Period (optimum K) p s := by
  obtain ⟨p,s,⟨P⟩⟩ := common_prices K opt
  exact ⟨p,s,periodic P⟩

end Multiplicidad.Nucleos
