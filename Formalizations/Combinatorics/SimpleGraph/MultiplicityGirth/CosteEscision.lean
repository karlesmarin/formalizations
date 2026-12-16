/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EscisionVertice

/-!
# Conservación del rango y del peso al escindir vértices

La proyección que olvida la arista nueva establece una biyección entre las palabras del grafo escindido y las iniciales. Dar longitud cero a esa arista conserva el peso de todas las palabras, la masa y el rango.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Prueba de la igualdad de los costes para la operación de escisión del lema 2.2 de Kennard, Wiemeler y Wilking a escala entera. Se aprovecha la contracción de una arista nula ya comprobada en ContraerCero.

## Main results

* `project_inj`: La paridad determina el bit de la nueva arista
* `expand_count`: La escisión mantiene exactamente el cardinal del código
* `expand_weight`: La escisión conserva los pesos de las palabras
* `expand_state`: Se conservan rango, distancia mínima y masa
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Nucleos
open scoped Classical
noncomputable section

variable {V E R : Type}

def grow [Zero R] (x : E → R) (a : Option E) := Option.elim a 0 x

variable [Fintype E] {G : Multi V E} {v : V} {A : Finset E}

theorem fill_merged {e : E} (ne : G.src e ≠ G.dst e) {x : E → ZMod 2}
    (h : ∀ f : V → ZMod 2, test G x (fun a => f (merge (G.src e) (G.dst e) a)) = 0) :
    Valid G (fill G e (omitEdge e x)) :=
  fill_valid ne (fun f => (test_merged G e x f).symm.trans (h f))

theorem project_inj {x y : Option E → ZMod 2} (hx : Valid (expand G v A) x)
    (hy : Valid (expand G v A) y) (eq : forget x = forget y) : x = y := by
  have h : omitEdge none x = omitEdge none y := by
    funext a
    rcases a with ⟨_|i,ne⟩
    · exact (ne rfl).elim
    · exact congrFun eq i
  funext i
  cases i with
  | none => exact bit_forced (fresh G v A) hx hy h
  | some i => exact congrFun eq i

theorem expand_count (G : Multi V E) (v : V) (A : Finset E) :
    Nat.card (Words (expand G v A)) = Nat.card (Words G) := by
  let proj (x : Words (expand G v A)) : Words G := ⟨forget x.val,project_valid x.property⟩
  have bij : Function.Bijective proj := by
    refine ⟨fun x y eq => Subtype.ext (project_inj x.property y.property
      (congrArg Subtype.val eq)),?_⟩
    intro x
    let bits := omitEdge none (grow x.val)
    have valid := (undo_valid G v A (grow x.val)).mpr x.property
    refine ⟨⟨fill (expand G v A) none bits,fill_merged (fresh G v A) valid⟩,
      Subtype.ext ?_⟩
    funext i
    exact congrFun (omit_fill (expand G v A) none bits) ⟨some i,Option.some_ne_none i⟩
  exact Nat.card_congr (Equiv.ofBijective proj bij)

theorem expand_weight (w : E → Nat) (x : Option E → ZMod 2) :
    weight (grow w) x = weight w (forget x) := by
  rw [weight_sum,Fintype.sum_option,weight_sum,show grow w none = 0 by rfl,ite_self,zero_add]
  rfl

theorem expand_state {b d m : Nat} {w : E → Nat} (state : Realizes G b d m w)
    (v : V) (A : Finset E) : Realizes (expand G v A) b d m (grow w) := by
  refine ⟨(expand_count G v A).trans state.1,?_,?_⟩
  · intro x hx ne
    have nz : forget x ≠ 0 := fun h => ne (project_inj hx (zero_valid _) h)
    rw [expand_weight]
    exact state.2.1 _ (project_valid hx) nz
  · simpa [cost,Fintype.sum_option,grow] using state.2.2

end

end Multiplicidad.KWW
