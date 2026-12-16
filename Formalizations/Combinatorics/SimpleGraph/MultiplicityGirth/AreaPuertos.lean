/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DiscosPuertos

/-!
# Empaquetamiento exacto con longitudes enteras no negativas

Para una familia finita de enlaces orientables en un grafo de
puertos sin puentes, de cintura al menos g≥3 y m aristas, las dos
desigualdades de separación del artículo implican el recuento
Σ (g−2ℓ)₊² + mg ≤ m². Los enlaces pueden tener longitud cero.
Se usa la inyección de la banda de AreaBanda y las celdas de
DiscosPuertos. No se presupone que los centros pertenezcan a la
misma componente.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Forma exacta en enteros de la ecuación de empaquetamiento con enlaces de longitud cero.

## Main results

* `Tested.embedding`: Inyección de la suma disjunta de todos los discos y la banda.
* `Tested.area`: Desigualdad de empaquetamiento para cualquier sistema separado.
-/

@[expose] public section

namespace Multiplicidad.Puertos

open SimpleGraph Multiplicidad.Tramos
open scoped ENat Classical

variable {V I : Type} [DecidableEq V] [Fintype V] {H : SimpleGraph V} {g : Nat}

variable (T : Tested H I g)

abbrev Tested.samples :=
  (Σ a : I, Bool × Quad (g-2*T.len a)) ⊕ (H.Dart × Fin (4*g))

omit [Fintype V] in
theorem Tested.embedding (hg : (g : ℕ∞) ≤ H.egirth)
    (h3 : 3 ≤ g) (freeEdges : Bridgeless H) :
    ∃ f : T.samples → Cell H, Function.Injective f := by
  choose balls bi contained using T.points freeEdges hg
  choose band si near using band_points h3 freeEdges hg
  let f : T.samples → Cell H := Sum.elim
    (fun z => balls z.1 z.2.1 z.2.2)
    (fun z => (z.1,band z.1 z.2))
  refine ⟨f,?_⟩
  rintro (⟨a,i,x⟩|⟨d,r⟩) (⟨b,j,y⟩|⟨e,s⟩) h
  · change balls a i x = balls b j y at h
    have qa := contained a i x
    rw [h] at qa
    have eq : a = b := by
      by_contra ne
      exact T.apart ne qa (contained b j y)
    subst b
    have dir := T.direction qa (contained a j y)
    subst j
    rw [bi a i h]
  · change balls a i x = (e,band e s) at h
    have qa := contained a i x
    rw [h] at qa
    exact False.elim (T.outside qa (near e s))
  · change (d,band d r) = balls b j y at h
    have qb := contained b j y
    rw [← h] at qb
    exact False.elim (T.outside qb (near d r))
  · change (d,band d r) = (e,band e s) at h
    have eq : d = e := congrArg Prod.fst h
    subst e
    have same : r = s := si d (congrArg Prod.snd h)
    subst s
    rfl

theorem Tested.area [Fintype I] (hg : (g : ℕ∞) ≤ H.egirth) (h3 : 3 ≤ g)
    (freeEdges : Bridgeless H) :
    let m := Nat.card H.edgeSet
    (∑ a, (g-2*T.len a)^2) + m*g ≤ m*m := by
  obtain ⟨f,inj⟩ := T.embedding hg h3 freeEdges
  have cnt := Fintype.card_le_of_injective f inj
  have dart : Fintype.card H.Dart = 2*Nat.card H.edgeSet := by
    rw [H.dart_card_eq_twice_card_edges,H.edgeFinset_card,Nat.card_eq_fintype_card]
  have each (K : Nat) : Fintype.card (Bool × Quad K) = 8*K^2 := by
    simp [Quad,Square,sq]
    omega
  simp only [Tested.samples,Cell,Eighth,Fintype.card_sum,Fintype.card_sigma,each,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,dart,← Finset.mul_sum] at cnt
  have num (m : Nat) : 2*m*(4*g) = 8*(m*g) ∧ 2*m*(2*m*2) = 8*(m*m) := by
    simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [(num _).1,(num _).2] at cnt
  dsimp only
  omega

end Multiplicidad.Puertos
