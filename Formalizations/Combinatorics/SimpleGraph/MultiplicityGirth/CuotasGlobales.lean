/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotaVariable

/-!
# Doble recuento en el soporte del grafo variable

Para una familia de selecciones de aristas con cuotas totales comunes de
valor a lo sumo dos, se cuenta el número W de vértices de cuota variable uno.
El doble recuento da W + 2r = 2v, donde r es el número de aristas variables
escogidas por cada selección y v es el orden del soporte. Además W ≤ v ≤ m
y 3v ≤ 2m + W. Para q tramos y p pares de extremos se deducen las cotas del
artículo de la igualdad de recuento W = 2(q + p). Esta aplicación se enuncia
con la igualdad explícita y no presupone una descomposición geométrica.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Pruebas aritméticas y de incidencia sobre Finset, con la cuota entera de los recorridos tratada en CuotaVariable.

## Main results

* `handshake`: Doble recuento de cualquier subconjunto de las aristas sobre el soporte.
* `degree_totals`: Identidad de cuotas y cotas para el número de vértices del soporte.
* `stretch_bounds`: Cotas del número de tramos a partir de las parejas de cuota uno.
* `common_order`: El número de aristas comunes determina la igualdad para el orden de la unión.
-/

@[expose] public section

namespace Multiplicidad.Cuota

open SimpleGraph Multiplicidad.Betti
open scoped Classical
noncomputable section

variable {V ι : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

def vertices (H : SimpleGraph V) : Finset V := H.support.toFinite.toFinset

omit [DecidableEq V] in
@[simp] theorem mem_vertices {H : SimpleGraph V} {x : V} :
    x ∈ vertices H ↔ x ∈ H.support := Set.Finite.mem_toFinset _

omit [DecidableEq V] in
theorem support_size (H : SimpleGraph V) : (vertices H).card = Nat.card H.support :=
  (Set.ncard_eq_toFinset_card H.support).symm.trans (Nat.card_coe_set_eq _).symm

theorem handshake (H : SimpleGraph V) (T : Finset (Sym2 V)) (hs : T ⊆ edges H) :
    ∑ x ∈ vertices H, hits T x = 2 * T.card := by
  have count (x : V) : hits T x = ∑ e ∈ T, (if x ∈ e then 1 else 0 : ℕ) := by
    simp [hits, star]
  have two (e : Sym2 V) (he : e ∈ T) :
      ∑ x ∈ vertices H, (if x ∈ e then 1 else 0 : ℕ) = 2 := by
    induction e using Sym2.ind with
    | _ a b =>
      have h : H.Adj a b := mem_edges.mp (hs he)
      have f : (vertices H).filter (fun x => x ∈ s(a,b)) = {a,b} := by
        ext x
        rw [Finset.mem_filter, mem_vertices, Sym2.mem_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨And.right, fun hx => ⟨hx.elim (fun h' => h'.symm ▸ h.mem_support_left)
          (fun h' => h'.symm ▸ h.mem_support_right), hx⟩⟩
      simp only [← Finset.sum_filter, f, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp [h.ne]
  simp only [count]
  rw [Finset.sum_comm, Finset.sum_congr rfl two]
  simp [Nat.mul_comm]

variable (S : ι → Finset (Sym2 V))

def ones (i : ι) :=
  (vertices (variableGraph S)).filter fun x => hits (S i ∩ edges (variableGraph S)) x = 1

theorem degree_totals (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (hr : Same S)
    (i : ι) :
    let H := variableGraph S
    let W := (ones S i).card
    let v := Nat.card H.support
    let m := Nat.card H.edgeSet
    W + 2 * (S i ∩ edges H).card = 2*v ∧ W ≤ v ∧ v ≤ m ∧ 3*v ≤ 2*m + W := by
  let H := variableGraph S
  let E := edges H
  let T := S i ∩ E
  let A := vertices H
  let χ (x : V) : ℕ := if hits T x = 1 then 1 else 0
  have total : ∑ x ∈ A, χ x = (ones S i).card := by
    simp [χ, ones, A, T, E, H]
  have wt : (ones S i).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
  have both (x : V) (hx : x ∈ A) :
      χ x + hits T x = 2 ∧ 3 ≤ hits E x + χ x := by
    have facts : 1 ≤ hits T x ∧ hits T x ≤ 2 ∧ hits T x < hits E x := by
      obtain ⟨h₁,h₂,h₃,_⟩ := quota S hs hr x (mem_vertices.mp hx) i
      exact ⟨h₁,h₂,h₃⟩
    unfold χ
    split <;> omega
  have sum₁ : ∑ x ∈ A, (χ x + hits T x) = ∑ _ ∈ A, 2 := by
    exact Finset.sum_congr rfl (fun x hx => (both x hx).1)
  have sum₂ : ∑ _ ∈ A, 3 ≤ ∑ x ∈ A, (hits E x + χ x) :=
    Finset.sum_le_sum (fun x hx => (both x hx).2)
  have hT : ∑ x ∈ A, hits T x = 2*T.card := handshake H T Finset.inter_subset_right
  have hE : ∑ x ∈ A, hits E x = 2*E.card := handshake H E (Finset.Subset.refl _)
  rw [Finset.sum_add_distrib, total, hT, Finset.sum_const, smul_eq_mul] at sum₁
  rw [Finset.sum_add_distrib, total, hE, Finset.sum_const, smul_eq_mul] at sum₂
  change _ ∧ _ ∧ _ ∧ _
  rw [← size, ← support_size]
  change (ones S i).card + 2*T.card = 2*A.card ∧ (ones S i).card ≤ A.card ∧
    A.card ≤ E.card ∧ 3*A.card ≤ 2*E.card + (ones S i).card
  omega

theorem stretch_bounds (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (hr : Same S)
    (i : ι) (p q : ℕ) (hW : (ones S i).card = 2*(q+p)) :
    let H := variableGraph S
    let m := Nat.card H.edgeSet
    let c := Nat.card (H.induce H.support).ConnectedComponent
    2*(q+p) ≤ m ∧ m + 3*c ≤ 2*(q+p) + 3*betti H ∧ 2*(q+p) ≤ Nat.card H.support := by
  have h := degree_totals S hs hr i
  dsimp only [betti] at h ⊢
  omega

theorem common_order (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (hr : Same S)
    (i : ι) (n p q : ℕ) (hW : (ones S i).card = 2*(q+p))
    (hn : (S i).card + p = n) :
    n + q = Nat.card (variableGraph S).support + (S i \ edges (variableGraph S)).card := by
  have h := (degree_totals S hs hr i).1
  have e := Finset.card_sdiff_add_card_inter (S i) (edges (variableGraph S))
  omega

end

end Multiplicidad.Cuota
