/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TramoSistolico

/-!
# Precio de una parte cúbica separada

En un grafo cúbico simple finito con una arista, dos estrellas contiguas cubren cinco aristas. Con la identidad de grados y la fórmula del rango se obtiene rango al menos tres y por tanto coste al menos 2d cuando la distancia es d ≥ 3. La cota pasa a toda parte no vacía de aristas que contenga las estrellas enteras de sus extremos. Admite vértices aislados y longitudes naturales nulas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primer paso para descartar componentes separadas. No usa conectividad como hipótesis.

## Main results

* `cubic_rank`: Rango al menos tres por componente cúbica no trivial.
* `closed_mass`: Coste de una parte cerrada por incidencia.
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Sistole Multiplicidad.Nucleos Multiplicidad.Betti
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E} {w : E → Nat}
variable {d : Nat}

theorem cubic_total (hs : Simple G) (cub : Cubic G) :
    (active G).card*3 = 2*Nat.card E := by
  have eq := sum_valence hs
  rw [Finset.sum_congr rfl cub,Finset.sum_const,smul_eq_mul] at eq
  exact eq

theorem cubic_rank (hs : Simple G) (cub : Cubic G) (e : E) : 3 ≤ rank G := by
  have five := Finset.card_le_univ (patch G e)
  rw [patch_card hs cub,← Nat.card_eq_fintype_card] at five
  have total := cubic_total hs cub
  have pos := Finset.card_pos.mpr (show (active G).Nonempty from
    ⟨G.src e,touched (left_star G e)⟩)
  rw [← active_card hs] at pos
  let _ := (Nat.card_pos_iff.mp pos).1
  have cc := Nat.card_pos (α := ((readGraph G).induce (readGraph G).support).ConnectedComponent)
  rw [← read_rank hs (word_count G),betti,read_size hs,active_card hs]
  omega

theorem closed_mass (hs : Simple G) (cub : Cubic G) (hw : Distance G d w) (hd : 3 ≤ d)
    (R : Finset E) (i : E) (hi : i ∉ R)
    (h : ∀ a ∉ R, ∀ b ∈ patch G a, b ∉ R) :
    2*d ≤ cost (keep R w) := by
  have simple : Simple (remains G R) :=
    ⟨fun a => hs.1 a.val,fun _ _ he => Subtype.ext (hs.2 he)⟩
  have cubic : Cubic (remains G R) := by
    intro x hx
    obtain ⟨a,ha⟩ := active_iff.mp hx
    have mem : a.val ∈ star G x := star_iff.mpr ((star_iff (G := remains G R)).mp ha)
    have matchStar : (star (remains G R) x).image Subtype.val = star G x := by
      ext b
      rw [Finset.mem_image]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact star_iff.mpr ((star_iff (G := remains G R)).mp hy)
      intro hb
      have sub : b ∈ patch G a.val := by
        rcases star_iff.mp mem with rfl|rfl
        · exact Finset.mem_union.mpr (Or.inl hb)
        exact Finset.mem_union.mpr (Or.inr hb)
      exact ⟨⟨b,h _ a.property _ sub⟩,star_iff.mpr ((star_iff (G := G)).mp hb),rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective,matchStar]
    exact cub x (touched mem)
  have r := cubic_rank simple cubic ⟨i,hi⟩
  have pos : 0 < rank (remains G R) := by omega
  have s : Realizes (remains G R) (rank (remains G R)) d (cost (keep R w)) (keep R w) :=
    ⟨word_count _,remaining_distance hw R,rfl⟩
  have low := (show (↑(2 : Nat) : ℝ) ≤ c 3 by norm_num [three_exact]).trans
    (c_mono (by decide) r)
  have fit := (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg d : (0 : ℝ) ≤ d)).trans
    (size_lower pos (integer_length hd s))
  exact_mod_cast fit

end

end Multiplicidad.KWW
