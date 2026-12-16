/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TramoSistolico

/-!
# Descarte de triángulos para los rangos siete y nueve

En un grafo simple con longitudes naturales y distancia d ≥ 3, cada triángulo da una palabra de peso al menos d. Si el rango es siete, al borrar su arista de mayor peso queda rango al menos seis. Para rango nueve se pueden borrar las tres aristas. La cota del rango seis cuesta 3d en ambos argumentos. Se permite que el grafo esté desconectado. Se obtiene la cota buscada solo en presencia de un triángulo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Casos cortos de la tabla de precios. No usa programas externos de enumeración.

## Main results

* `triangle_word`: Palabra de tres aristas y su cota de peso.
* `triangle_seven`: Cota 10/3 si hay triángulo en rango siete.
* `triangle_nine`: Cota 4 si hay triángulo en rango nueve.
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Sistole
open scoped Classical
noncomputable section

variable {V E : Type} {G : Multi V E} {w : E → Nat} {d m : Nat}

def TriangleFree (G : Multi V E) : Prop :=
  ∀ x y z, (readGraph G).Adj x y → (readGraph G).Adj y z → ¬ (readGraph G).Adj z x

theorem adj_label (hs : Simple G) {x y : V} (h : (readGraph G).Adj x y) :
    ∃ i, edge G i = s(x,y) := by
  have mem : s(x,y) ∈ (readGraph G).edgeSet := h
  rwa [read_edges hs] at mem

theorem col_label {x y : V} {i : E} (h : edge G i = s(x,y)) (f : V → ZMod 2) :
    col G f i = f x + f y := by
  rcases Sym2.eq_iff.mp h with ⟨l,r⟩|⟨l,r⟩ <;> simp [col,l,r,add_comm]

variable [Fintype E]

theorem triangle_word (hs : Simple G) (state : Distance G d w) (h : ¬ TriangleFree G) :
    ∃ T : Finset E, T.card = 3 ∧ d ≤ ∑ e ∈ T, w e := by
  unfold TriangleFree at h
  push Not at h
  obtain ⟨x,y,z,xy,yz,zx⟩ := h
  obtain ⟨i,hi⟩ := adj_label hs xy
  obtain ⟨j,hj⟩ := adj_label hs yz
  obtain ⟨k,hk⟩ := adj_label hs zx
  have ij : i ≠ j := by
    rintro rfl
    rcases Sym2.eq_iff.mp (hi.symm.trans hj) with h|h
    · exact xy.ne h.1
    exact zx.ne h.1.symm
  have jk : j ≠ k := by
    rintro rfl
    rcases Sym2.eq_iff.mp (hj.symm.trans hk) with h|h
    · exact yz.ne h.1
    exact xy.ne h.1.symm
  have ik : i ≠ k := by
    rintro rfl
    rcases Sym2.eq_iff.mp (hi.symm.trans hk) with h|h
    · exact zx.ne h.1.symm
    exact yz.ne h.2
  have nm : i ∉ ({j,k} : Finset E) := by simp [ij,ik]
  have ok : Valid G (light {i,j,k}) := by
    intro f
    rw [test_support,light_support,Finset.sum_insert nm,Finset.sum_pair jk,
      col_label hi,col_label hj,col_label hk]
    exact (by decide : ∀ a b c : ZMod 2, a+b+(b+c+(c+a)) = 0) _ _ _
  have low := state _ ok (light_nonzero (Finset.insert_nonempty _ _))
  rw [weight,light_support] at low
  exact ⟨_,by rw [Finset.card_insert_of_notMem nm,Finset.card_pair jk],low⟩

variable [Fintype V]

theorem triangle_seven (hs : Simple G) (state : Realizes G 7 d m w)
    (hd : 3 ≤ d) (h : ¬ TriangleFree G) : 10*d ≤ 3*m := by
  obtain ⟨T,sz,lo⟩ := triangle_word hs state.2.1 h
  obtain ⟨e,_,greatest⟩ := Finset.exists_max_image T w (Finset.card_pos.mp (by omega))
  have cap : (∑ i ∈ T, w i) ≤ ∑ _i ∈ T, w e := Finset.sum_le_sum greatest
  rw [Finset.sum_const,smul_eq_mul,sz] at cap
  have cut : Forces G {e} {e} := fun _ _ z => z
  have left := mass_left (a := 6) (A := 3) state hd cut (by simp) (by decide)
    (by norm_num [six_exact])
  rw [Finset.sum_singleton] at left
  omega

theorem triangle_nine (hs : Simple G) (state : Realizes G 9 d m w)
    (hd : 3 ≤ d) (h : ¬ TriangleFree G) : 4*d ≤ m := by
  obtain ⟨T,sz,lo⟩ := triangle_word hs state.2.1 h
  have cut : Forces G T T := fun _ _ z => z
  have left := mass_left (a := 6) (A := 3) state hd cut (by omega) (by decide)
    (by norm_num [six_exact])
  omega

end

end Multiplicidad.KWW
