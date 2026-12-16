/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Incidencia

/-!
# Dimensión exacta del código binario de ciclos

La matriz de incidencia tiene por filas los vértices incidentes y por columnas las aristas de un grafo simple finito. Las funciones constantes en cada componente dan todo el núcleo de la traspuesta. La nulidad de la matriz original es por tanto exactamente el primer número de Betti, incluso en grafos inconexos y con vértices aislados.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba completa la desigualdad nullity_le del módulo Incidencia sin suponer una base elegida de ciclos.

## Main results

* `constant_rows`: Las funciones por componente anulan la traspuesta
* `transpose_exact`: Nulidad izquierda igual al número de componentes del soporte
* `dimension`: Dimensión del código binario de ciclos
-/

@[expose] public section

namespace Multiplicidad.Ciclos

open SimpleGraph Matrix Module Multiplicidad.Betti
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] (H : SimpleGraph V)
variable [Fintype H.support]

theorem constant_rows (f : (H.induce H.support).ConnectedComponent → ZMod 2) :
    (incidence H)ᵀ.mulVecLin (fun x => f ((H.induce H.support).connectedComponentMk x)) = 0 := by
  funext e
  obtain ⟨e,he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    have a : H.Adj x y := he
    let u : H.support := ⟨x, ⟨y,a⟩⟩
    let v : H.support := ⟨y, ⟨x,a.symm⟩⟩
    have h : (H.induce H.support).Adj u v := a
    have eq := on_edge H (fun x => f ((H.induce H.support).connectedComponentMk x)) h
    rw [ConnectedComponent.connectedComponentMk_eq_of_adj h,ZModModule.add_self] at eq
    exact eq

variable [Fintype (H.induce H.support).ConnectedComponent]

theorem transpose_exact :
    finrank (ZMod 2) (LinearMap.ker (incidence H)ᵀ.mulVecLin) =
      Fintype.card (H.induce H.support).ConnectedComponent := by
  let G := H.induce H.support
  let D := LinearMap.ker (incidence H)ᵀ.mulVecLin
  let lift : (G.ConnectedComponent → ZMod 2) →ₗ[ZMod 2] D :=
    { toFun := fun f => ⟨fun x => f (G.connectedComponentMk x),
        LinearMap.mem_ker.mpr (constant_rows H f)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective lift := by
    intro f g h
    funext c
    obtain ⟨v,hv⟩ : ∃ v, G.connectedComponentMk v = c := Quot.exists_rep c
    rw [← hv]
    exact congrFun (congrArg Subtype.val h) v
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi] at bound
  exact le_antisymm (transpose_bound H) bound

variable [Fintype H.edgeSet]

def code := LinearMap.ker (incidence H).mulVecLin

theorem dimension : finrank (ZMod 2) (code H) = betti H := by
  have col := (incidence H).mulVecLin.finrank_range_add_finrank_ker
  have row := (incidence H)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at col row
  change (incidence H).rank + _ = _ at col
  change (incidence H)ᵀ.rank + _ = _ at row
  rw [Matrix.rank_transpose, transpose_exact] at row
  unfold betti code
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

end

end Multiplicidad.Ciclos
