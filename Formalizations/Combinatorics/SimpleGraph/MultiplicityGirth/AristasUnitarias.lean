/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LecturaSimple

/-!
# La distancia tres descarta lazos y aristas paralelas al terminar

Un lazo genera una palabra de una arista y dos aristas paralelas una palabra de dos aristas. Con pesos enteros unitarios y distancia al menos tres ambas posibilidades quedan excluidas. Se recupera en consecuencia un grafo simple de rango, cintura mínima y coste prescritos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La exclusión de lazos con peso menor que d sirve también antes de subdividir. La conclusión de simplicidad usa específicamente d≥3 y pesos unitarios.

## Main results

* `no_light_loop`: Todo lazo pesa al menos d
* `no_light_pair`: Dos aristas paralelas distintas suman peso al menos d
* `unit_simple`: A distancia al menos tres el multigrafo unitario es simple
* `unit_recover`: Realización gráfica de un sistema unitario verificado
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open Multiplicidad.Longitudes
open scoped ENat Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Multi V E} {d b m : Nat} {w : E → Nat}

def light (T : Finset E) (i : E) : ZMod 2 := if i ∈ T then 1 else 0

theorem light_support (T : Finset E) : support (light T) = T := by
  ext i
  by_cases h : i ∈ T <;> simp [support,light,h]

theorem light_nonzero {T : Finset E} (h : T.Nonempty) : light T ≠ 0 :=
  (support_nonempty _).mp (by rwa [light_support])

theorem no_light_loop (h : Distance G d w) {e : E} (low : w e < d) :
    G.src e ≠ G.dst e := by
  intro eq
  have good : Valid G (light {e}) := by
    intro f
    rw [test_support,light_support,Finset.sum_singleton,col,eq,ZModModule.add_self]
  have high := h _ good (light_nonzero (Finset.singleton_nonempty e))
  rw [weight,light_support,Finset.sum_singleton] at high
  exact low.not_ge high

theorem no_light_pair (h : Distance G d w) {i j : E} (low : w i + w j < d)
    (eq : edge G i = edge G j) : i = j := by
  by_contra ne
  have good : Valid G (light {i,j}) := by
    intro f
    have same : col G f i = col G f j := by
      rcases Sym2.eq_iff.mp eq with ⟨l,r⟩|⟨l,r⟩ <;> simp [col,l,r,add_comm]
    rw [test_support,light_support,Finset.sum_pair ne,same,ZModModule.add_self]
  have high := h _ good (light_nonzero (Finset.insert_nonempty _ _))
  rw [weight,light_support,Finset.sum_pair ne] at high
  exact low.not_ge high

theorem unit_simple (hd : 3 ≤ d) (h : Distance G d (fun _ => 1)) : Simple G :=
  ⟨fun _ => no_light_loop h (by omega),fun _ _ eq => no_light_pair h (by omega) eq⟩

theorem unit_recover [Fintype V] (hd : 3 ≤ d) (h : Realizes G b d m w)
    (ones : ∀ e, w e = 1) : m ∈ Lengths b d := by
  have eq : w = fun _ => 1 := funext ones
  rw [eq] at h
  exact read_length (unit_simple hd h.2.1) h

end

end Multiplicidad.Subdivision
