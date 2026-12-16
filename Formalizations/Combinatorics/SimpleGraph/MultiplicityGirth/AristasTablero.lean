/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PaseosAntipodas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotaPar

/-!
# Cintura de la construcción a partir de subconjuntos sin extremos libres

Una familia de aristas con paridad par en cada vértice permite continuar por una arista diferente en ambos sentidos. Proyectar los vértices del tablero a sus coordenadas preserva esta propiedad. Para acotar por debajo la cintura basta contar todos los conjuntos finitos no vacíos de aristas de la construcción que cumplen esta condición.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La reducción se aplica con al menos dos pares de puertos y longitudes positivas. La cota de cardinal de tales conjuntos se conserva como premisa en este módulo.

## Main results

* `even_onward`: Continuación sin retroceso en cada arista de una familia par
* `frame_girth`: Reducción de la cintura al recuento en coordenadas del tablero
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Paridad Multiplicidad.Cuota Multiplicidad.Saturacion
open scoped ENat Classical

variable {V : Type} [DecidableEq V] {T : Finset (Sym2 V)} {u v : V}

theorem even_onward (even : EvenEdges T) (e : s(u,v) ∈ T) :
    ∃ w, w ≠ v ∧ s(u,w) ∈ T := by
  by_contra miss
  have eq : Cuota.star T u = {s(u,v)} := by
    ext f
    rw [Cuota.star,Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨h,m⟩
      obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp m
      have d : w = v := by
        by_contra a
        exact miss ⟨w,a,h⟩
      rw [d]
    · rintro rfl
      exact ⟨e,by simp⟩
  have t := even u
  rw [pulse_hits,hits,eq,Finset.card_singleton] at t
  exact one_ne_zero (by simpa only [Nat.cast_one] using t : (1 : ZMod 2) = 0)

structure Frame (r p : Nat) (L : Nat → Nat) where
  size : 2 ≤ r
  pos : ∀ i, 0 < L i
  E : Finset (Sym2 Site)
  nz : E.Nonempty
  wire : ∀ {x y : Site}, s(x,y) ∈ E → Wire r p L x y
  onward : ∀ {x y : Site}, s(x,y) ∈ E → ∃ z, z ≠ y ∧ s(x,z) ∈ E

variable {r p g : Nat} {L : Nat → Nat}

theorem frame_girth (hr : 2 ≤ r) (pos : ∀ i, 0 < L i)
    (bound : ∀ A : Frame r p L, g ≤ A.E.card) :
    (g : ℕ∞) ≤ (lattice r p L).egirth := by
  let _ : Finite (NodesOf r L) := finite_board r L
  let _ : Fintype (NodesOf r L) := Fintype.ofFinite _
  apply (girth_iff _ _).mpr
  intro B sub even nz
  let π := Sym2.map (Subtype.val : NodesOf r L → Site)
  let A := B.image π
  have lift {x y} (e : s(x,y) ∈ A) :
      ∃ (a b : NodesOf r L), s(a,b) ∈ B ∧ a.val = x ∧ b.val = y := by
    obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp e
    induction f using Sym2.ind with
    | _ a b =>
      change s(a.val,b.val) = s(x,y) at eq
      rcases Sym2.eq_iff.mp eq with d|d
      · exact ⟨a,b,hf,d⟩
      · exact ⟨b,a,by rwa [Sym2.eq_swap],d.2,d.1⟩
  have inc : ∀ {x y}, s(x,y) ∈ A → Wire r p L x y := by
    intro x y he
    obtain ⟨a,b,h,rfl,rfl⟩ := lift he
    exact lattice_edge (sub _ h)
  have extend : ∀ {x y}, s(x,y) ∈ A → ∃ z, z ≠ y ∧ s(x,z) ∈ A := by
    intro x y he
    obtain ⟨a,b,h,rfl,rfl⟩ := lift he
    obtain ⟨c,ne,hc⟩ := even_onward even h
    exact ⟨c.val,fun q => ne (Subtype.ext q),Finset.mem_image.mpr ⟨_,hc,rfl⟩⟩
  exact (bound ⟨hr,pos,A,nz.image π,inc,extend⟩).trans Finset.card_image_le

end Multiplicidad.Pareja
