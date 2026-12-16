/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AreaBanda
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum

/-!
# Empaquetamiento exacto por recuento en el producto de aristas

En el producto de un grafo H de m aristas consigo mismo hay 8m²
pares de puntos de las dos retículas. La banda aporta al menos 8mg y
cada tramo de longitud ℓ aporta al menos 8(g−2ℓ)₊² contando sus dos
orientaciones. Todos se inyectan a la vez. Tras dividir por ocho se
obtiene la desigualdad del empaquetamiento sin error de discretización.
Se requieren g ≥ 3, H sin puentes, H ≤ G, cintura de G al menos g y
tramos con cuerpos disjuntos por pares.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Forma entera exacta de la desigualdad de área empleada para varios caminos, sin postular datos métricos.

## Main results

* `product_embedding`: Inyección simultánea de la banda y de las bolas de ambas orientaciones.
* `area_count`: Desigualdad entera de los déficits cuadrados con el descuento completo de la banda.
-/

@[expose] public section

namespace Multiplicidad.Tramos

open SimpleGraph
open scoped ENat Classical

variable {V I : Type} [DecidableEq V] [Fintype V] {G H : SimpleGraph V} {g : Nat}

abbrev Region (R : I → Strip G H) (g : Nat) :=
  (Σ a : I, Bool × Quad (g-2*(R a).body.card)) ⊕ (H.Dart × Fin (4*g))

theorem product_embedding (sub : H ≤ G) (hg : (g : ℕ∞) ≤ G.egirth)
    (h3 : 3 ≤ g) (freeEdges : Bridgeless H) (R : I → Strip G H)
    (dis : ∀ a b, a ≠ b → Disjoint (R a).body (R b).body) :
    ∃ f : Region R g → Cell H, Function.Injective f := by
  have gh := hg.trans (egirth_anti sub)
  choose balls bi contained using fun a => ball_points freeEdges gh (R a)
  choose band si near using band_points h3 freeEdges gh
  let f : Region R g → Cell H := Sum.elim
    (fun z => balls z.1 z.2.1 z.2.2)
    (fun z => (z.1,band z.1 z.2))
  refine ⟨f,?_⟩
  rintro (⟨a,i,x⟩|⟨d,r⟩) (⟨b,j,y⟩|⟨e,s⟩) h
  · change balls a i x = balls b j y at h
    have qa := contained a i x
    rw [h] at qa
    have eq : a = b := by
      by_contra ne
      exact ball_separation sub hg (dis a b ne) qa (contained b j y)
    subst b
    have dir := ball_direction sub hg qa (contained a j y)
    subst j
    rw [bi a i h]
  · change balls a i x = (e,band e s) at h
    have qa := contained a i x
    rw [h] at qa
    exact False.elim (ball_excludes_band sub hg qa (near e s))
  · change (d,band d r) = balls b j y at h
    have qb := contained b j y
    rw [← h] at qb
    exact False.elim (ball_excludes_band sub hg qb (near d r))
  · change (d,band d r) = (e,band e s) at h
    have eq : d = e := congrArg Prod.fst h
    subst e
    have same : r = s := si d (congrArg Prod.snd h)
    subst s
    rfl

theorem area_count [Fintype I] (sub : H ≤ G) (hg : (g : ℕ∞) ≤ G.egirth)
    (h3 : 3 ≤ g) (freeEdges : Bridgeless H) (R : I → Strip G H)
    (dis : ∀ a b, a ≠ b → Disjoint (R a).body (R b).body) :
    let m := Nat.card H.edgeSet
    (∑ a, (g-2*(R a).body.card)^2) + m*g ≤ m*m := by
  obtain ⟨f,inj⟩ := product_embedding sub hg h3 freeEdges R dis
  have cnt := Fintype.card_le_of_injective f inj
  have dart : Fintype.card H.Dart = 2*Nat.card H.edgeSet := by
    rw [H.dart_card_eq_twice_card_edges,H.edgeFinset_card,Nat.card_eq_fintype_card]
  have each (K : Nat) : Fintype.card (Bool × Quad K) = 8*K^2 := by
    simp [Quad,Square,sq]
    omega
  simp only [Region,Cell,Eighth,Fintype.card_sum,Fintype.card_sigma,each,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,dart,← Finset.mul_sum] at cnt
  have num (m : Nat) : 2*m*(4*g) = 8*(m*g) ∧ 2*m*(2*m*2) = 8*(m*m) := by
    simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [(num _).1,(num _).2] at cnt
  dsimp only
  omega

end Multiplicidad.Tramos
