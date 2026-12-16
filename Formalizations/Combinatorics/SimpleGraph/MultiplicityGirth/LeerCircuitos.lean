/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParidadCircuitos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RamaUniversal

/-!
# De los circuitos de una hoja a palabras de distancia al menos d

Una realización de un patrón en un grafo simple da una lectura inyectiva de sus aristas no ordenadas. Los recorridos aceptados tienen aristas presentes, sin repetición, y suma de columnas nula. Su imagen bajo la lectura es el soporte de una palabra no nula. Si la distancia es d, el peso de esta palabra es al menos d. Se permite que las longitudes naturales sean cero.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Puente entre el comprobador booleano y las palabras binarias del multigrafo. El tipo de aristas se supone no vacío para poder extender la lectura fuera de su dominio.

## Main results

* `Picture.edgeReading`: Lectura inyectiva de los índices legales.
* `one_word_cost`: Peso mínimo de un circuito aceptado.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

open Multiplicidad.Subdivision Multiplicidad.KWW
open scoped Classical
noncomputable section

def marked (a : Nat) := (Finset.range 256).filter (Legal a)

theorem marked_iff {a e : Nat} : e ∈ marked a ↔ Legal a e := by
  rw [marked,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨by have := h.1; omega,h⟩⟩

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E}
variable {k a z d : Nat} {f : Nat → V} {w : E → Nat}

def Reads (G : Multi V E) (a : Nat) (f : Nat → V) (r : Nat → E) : Prop :=
  Set.InjOn r (↑(marked a) : Set Nat) ∧
  ∀ e ∈ marked a, edge G (r e) = s(f (e/16),f (e%16))

theorem Picture.edgeReading [Nonempty E] (h : Picture G k a f) (hs : Simple G) :
    ∃ r : Nat → E, Reads G a f r := by
  have pair (e) (he : e ∈ marked a) : e/16 < k ∧ e%16 < k ∧
      (readGraph G).Adj (f (e/16)) (f (e%16)) := by
    obtain ⟨lt,_,p⟩ := marked_iff.mp he
    apply h.inc _ lt _ (by omega)
    rwa [Nat.div_add_mod e 16]
  have present (e) (he : e ∈ marked a) := adj_label hs (pair e he).2.2
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  let r (e : Nat) := if he : e ∈ marked a then (present e he).choose else e₀
  have ok (e) (he : e ∈ marked a) : edge G (r e) = s(f (e/16),f (e%16)) := by
    simpa [r,he] using (present e he).choose_spec
  refine ⟨r,?_,ok⟩
  intro i hi j hj eq
  have ei := ok _ hi
  rw [eq,ok _ hj] at ei
  obtain ⟨li,ri,_⟩ := pair _ hi
  obtain ⟨lj,rj,_⟩ := pair _ hj
  have ui := (marked_iff.mp hi).2.1
  have uj := (marked_iff.mp hj).2.1
  rcases Sym2.eq_iff.mp ei with ⟨l,r'⟩|⟨l,r'⟩
  · have := h.inj _ lj _ li l
    have := h.inj _ rj _ ri r'
    omega
  have := h.inj _ lj _ ri l
  have := h.inj _ rj _ li r'
  omega

omit [Fintype V] in
theorem one_word_cost {r : Nat → E} (read : Reads G a f r)
    (hw : Distance G d w) (ok : circuitOK a z = true) :
    d ≤ ∑ e ∈ (circuit z).toFinset, w (r e) := by
  obtain ⟨ne,nd,p⟩ := circuit_data ok
  let S := (circuit z).toFinset
  have sub : S ⊆ marked a :=
    fun e he => marked_iff.mpr (p e (List.mem_toFinset.mp he))
  have inj : Set.InjOn r (↑S : Set Nat) := read.1.mono sub
  have nonempty : (S.image r).Nonempty := by
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨_,Finset.mem_image.mpr ⟨e,List.mem_toFinset.mpr he,rfl⟩⟩
  have valid : Valid G (light (S.image r)) := by
    intro g
    rw [test_support,light_support,Finset.sum_image inj]
    have eq (e) (he : e ∈ S) : col G g (r e) = contribution (g ∘ f) e :=
      col_label (read.2 e (sub he)) g
    rw [Finset.sum_congr rfl eq,List.sum_toFinset _ nd,circuit_parity]
  have low := hw _ valid (light_nonzero nonempty)
  rw [weight,light_support,Finset.sum_image inj] at low
  exact low

end

end Multiplicidad.TablaCubica
