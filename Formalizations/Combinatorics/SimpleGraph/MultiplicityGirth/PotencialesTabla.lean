/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CorteCintura
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TopesSistole
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RecorteSistole

/-!
# Verificador de testigos de la tabla sistólica por potenciales

Se da una tabla de extremos y, por cada etiqueta, un potencial entero que separa sus extremos al menos d−1 y tiene salto a lo sumo uno en las demás aristas. Con d≥3 se excluyen lazos y paralelas. El criterio de cortes ya probado garantiza la cintura y la cuenta de aristas y vértices suministra la cota superior c_b≤m/d.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Esta aplicación de Corte.Safe no presupone ni conexidad ni regularidad, y sólo exige m+1≥n+b, b≥1. Es suficiente para los grafos de Kennard, Wiemeler y Wilking con longitudes unitarias, tras las subdivisiones enteras necesarias.

## Main results

* `potential_simple`: Las cotas de los potenciales excluyen lazos y paralelas
* `potential_safe`: El certificado verifica el criterio de cortes en el grafo leído
* `potential_price`: Una tabla verificada da directamente una cota superior del precio sistólico
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Corte Multiplicidad.Sistole Multiplicidad.Betti
open scoped ENat Classical
noncomputable section

variable {V E : Type} {G : Multi V E} {d : Nat} {f : E → V → Nat}

def Potential (G : Multi V E) (d : Nat) (f : E → V → Nat) : Prop :=
  (∀ i, f i (G.src i) + d ≤ f i (G.dst i) + 1) ∧
  (∀ i j, i ≠ j → f i (G.src j) ≤ f i (G.dst j) + 1 ∧ f i (G.dst j) ≤ f i (G.src j) + 1)

theorem potential_simple (hd : 3 ≤ d) (h : Potential G d f) : Simple G := by
  constructor
  · intro i eq
    have low := h.1 i
    rw [eq] at low
    omega
  intro i j eq
  by_contra ne
  have high := h.2 i j ne
  have low := h.1 i
  rcases Sym2.eq_iff.mp eq with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] at low <;> omega

theorem potential_safe (hd : 3 ≤ d) (h : Potential G d f) : Safe d (readGraph G).Adj := by
  have edges {u v : V} (a : (readGraph G).Adj u v) : ∃ i, edge G i = s(u,v) := by
    have m : s(u,v) ∈ (readGraph G).edgeSet := a
    rwa [read_edges (potential_simple hd h)] at m
  intro S sym sub nonempty
  obtain ⟨x,y,a⟩ := nonempty
  obtain ⟨i,hi⟩ := edges (sub a)
  have pick : S (G.src i) (G.dst i) := by
    rcases Sym2.eq_iff.mp hi with ⟨p,q⟩|⟨p,q⟩
    · rwa [p,q]
    rw [p,q]
    exact sym a
  refine ⟨_,_,pick,f i,h.1 i,?_⟩
  intro u v uv
  obtain ⟨j,hj⟩ := edges (sub uv)
  by_cases eq : i = j
  · subst j
    left
    rcases Sym2.eq_iff.mp hj with ⟨p,q⟩|⟨p,q⟩
    · exact Or.inl ⟨p.symm,q.symm⟩
    exact Or.inr ⟨q.symm,p.symm⟩
  right
  have bound : UnitGap (f i (G.src j)) (f i (G.dst j)) := h.2 i j eq
  rcases Sym2.eq_iff.mp hj with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] at bound
  · exact bound
  exact bound.flip

theorem potential_price {n m b : Nat} {H : Multi (Fin n) (Fin m)} {p : Fin m → Fin n → Nat}
    (hd : 3 ≤ d) (hb : 0 < b) (hm : 0 < m) (size : n+b ≤ m+1) (h : Potential H d p) :
    c b ≤ (m : ℝ) / d := by
  have edges := read_size (potential_simple hd h)
  rw [Nat.card_fin] at edges
  have excess := Inferior.rank_ge_excess (readGraph H) (by omega)
  rw [edges,Nat.card_fin] at excess
  have r : b ≤ betti (readGraph H) := by omega
  have hi := systolic (hb.trans_le r) (potential_safe hd h).egirth
  rw [edges] at hi
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < d by omega) : (0 : ℝ) < d)]
  exact (mul_le_mul_of_nonneg_right (c_mono hb r) (Nat.cast_nonneg d)).trans hi

end

end Multiplicidad.KWW
