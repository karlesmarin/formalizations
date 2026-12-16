/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ProgramaReducido
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.NumeroCadenas
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Powerset

/-!
# Catálogo finito de sistemas de ciclos provenientes de grafos de rango fijo

Cada sistema reducido se etiqueta por Fin n con n≤3b−3. Se conservan sólo los sistemas que proceden de suprimir las cadenas de un grafo simple finito conexo sin puentes y de rango b. Hay finitos conjuntos de restricciones posibles y cada entrada lleva la garantía de tener un modelo gráfico.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La finitud es matemática. La existencia de un modelo filtra el catálogo sin requerir un algoritmo de enumeración ni decidir isomorfismos. Dos multigrafos que producen los mismos conjuntos de ciclos etiquetados dan la misma entrada.

## Main results

* `chain_saturated`: Las restricciones de los ciclos son uniones completas de cadenas
* `catalog_finite`: Finitud del catálogo de sistemas realizables
* `family_model`: Toda entrada proviene de un grafo del rango indicado
* `entry_eq`: El catálogo recupera el programa reducido original
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Ciclos
open scoped ENat Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n b : Nat}

theorem chain_saturated (hp : 0 < betti G) (f : Chain G ≃ Fin n) :
    Saturated (graphCore G hp) (f ∘ chain) :=
  fun _ h _ _ eq => cycle_constant hp h (f.injective eq)

omit [DecidableEq V] in
theorem chain_surj (f : Chain G ≃ Fin n) : Function.Surjective (f ∘ chain) :=
  f.surjective.comp (chain_onto G)

def Model (b : Nat) (A : Core (Fin n)) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
    H.Connected ∧ betti H = b ∧ (∀ e ∈ H.edgeSet, ¬ H.IsBridge e) ∧
    ∃ (hp : 0 < betti H) (f : Chain H ≃ Fin n), A = narrow (graphCore H hp) (f ∘ chain)

abbrev Slot (b : Nat) := Σ m : Fin (3*b-3+1), Finset (Finset (Fin m.val))

abbrev Catalog (b : Nat) :=
  {u : Slot b // ∃ A : Core (Fin u.1.val), A.cycles = u.2 ∧ Model b A}

abbrev Column {b : Nat} (i : Catalog b) := Fin i.val.1.val

def family (b : Nat) (i : Catalog b) : Core (Column i) := i.property.choose

theorem catalog_finite (b : Nat) : Finite (Catalog b) := by infer_instance

theorem family_model (i : Catalog b) : Model b (family b i) :=
  i.property.choose_spec.2

variable {A : Core (Fin n)}

def entry (hn : n ≤ 3*b-3) (h : Model b A) : Catalog b :=
  ⟨⟨⟨n,by omega⟩,A.cycles⟩,A,rfl,h⟩

theorem core_ext {E : Type} {B C : Core E} (eq : B.cycles = C.cycles) : B = C := by
  cases B
  cases C
  congr

theorem entry_eq (hn : n ≤ 3*b-3) (h : Model b A) : family b (entry hn h) = A :=
  core_ext (entry hn h).property.choose_spec.1

end

end Multiplicidad.Nucleos
