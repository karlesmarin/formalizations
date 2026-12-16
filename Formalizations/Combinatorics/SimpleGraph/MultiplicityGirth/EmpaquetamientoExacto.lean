/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AreaProducto
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TramosFamilia
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AristasMinimas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PasoEmpaquetamiento

/-!
# Desigualdad de empaquetamiento para cualquier familia de caminos

Para una familia de caminos hamiltonianos con extremos fijos en un
grafo simple finito de cintura al menos g ≥ 3 se demuestra la desigualdad
con el término √(qm(m−g))/2, donde m y v cuentan aristas y vértices del
soporte variable y q se obtiene de cualquier fila. Ni la medida de las
bolas, ni la banda, ni los datos de los tramos se requieren como hipótesis.
La prueba convierte el recuento en octavos a los déficits reales exactos.
El resultado incluye q=0 y componentes disjuntas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cierre de la parte geométrica del argumento del Teorema 9.

## Main results

* `deficit_scale`: Conversión del déficit entero a la forma real.
* `area_exact`: Forma real de la cota de área.
* `path_order_bound`: Desigualdad de orden de la sección de varios caminos.
* `path_packed`: Versión utilizada por la estimación asintótica.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open SimpleGraph Multiplicidad.Betti Multiplicidad.Tramos Multiplicidad.Empaquetamiento
open scoped ENat Classical
noncomputable section

theorem deficit_scale (g l : Nat) :
    ((g-2*l : Nat) : ℝ)^2 = 4*deficit (g : ℝ) (l : ℝ)^2 := by
  have eq : ((g-2*l : Nat) : ℝ) = 2*deficit (g : ℝ) (l : ℝ) := by
    unfold deficit
    by_cases h : 2*l ≤ g
    · have h' : (2:ℝ)*l ≤ g := by exact_mod_cast h
      rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat,max_eq_right (by linarith)]
      linarith
    · have h' : (g : ℝ) ≤ 2*l := by exact_mod_cast (le_of_not_ge h)
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,max_eq_left (by linarith)]
      simp
  rw [eq,mul_pow]
  norm_num

variable {V I ι : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
variable {g : Nat} {u v : V}

theorem area_exact [Fintype I] (sub : H ≤ G) (hg : (g : ℕ∞) ≤ G.egirth)
    (h3 : 3 ≤ g) (freeEdges : Bridgeless H) (R : I → Strip G H)
    (dis : ∀ a b, a ≠ b → Disjoint (R a).body (R b).body) :
    let m := (Nat.card H.edgeSet : ℝ)
    4 * (∑ a, deficit g ((R a).body.card : ℝ)^2) ≤ m*(m-g) := by
  intro m
  have raw := area_count sub hg h3 freeEdges R dis
  have lift : (∑ a, ((g-2*(R a).body.card : Nat) : ℝ)^2) + m*g ≤ m*m := by
    unfold m
    exact_mod_cast raw
  simp_rw [deficit_scale] at lift
  rw [← Finset.mul_sum] at lift
  linarith

theorem path_order_bound (h3 : 3 ≤ g) (hg : (g : ℕ∞) ≤ G.egirth)
    (p : ι → G.Walk u v) (hp : ∀ i, (p i).IsHamiltonian) (i : ι) :
    let H := variableGraph (routeSets p)
    let m := (Nat.card H.edgeSet : ℝ)
    let q := (stretches (routeSets p) i : ℝ)
    (Nat.card H.support : ℝ) - q + q*g/2 - Real.sqrt (q*m*(m-g))/2 ≤ (Nat.card V : ℝ) := by
  intro H m q
  obtain ⟨I,fi,R,idx,dis,_,len⟩ := realise_stretches p hp i
  have sub : H ≤ G := (variable_le (routeSets p)).trans (join_le _ (route_sets_le p))
  have freeEdges : Bridgeless H := variable_no_bridge p hp
  let l (a : I) := ((R a).body.card : ℝ)
  have size : (Nat.card H.support : ℝ) + (∑ a, l a) ≤ (Nat.card V : ℝ) + q := by
    unfold q H l
    exact_mod_cast len
  have count : (Nat.card H.support : ℝ) - (Fintype.card I : ℝ) + (∑ a, l a) ≤
      (Nat.card V : ℝ) := by
    rw [idx]
    unfold q at size
    linarith
  have res := order_bound g m (Nat.card V) (Nat.card H.support) l count
    (area_exact sub hg h3 freeEdges R dis)
  rw [idx] at res
  exact res

theorem path_packed (h3 : 3 ≤ g) (hg : (g : ℕ∞) ≤ G.egirth)
    (p : ι → G.Walk u v) (hp : ∀ i, (p i).IsHamiltonian) (i : ι) :
    Packed (routeSets p) g i := by
  obtain ⟨a,b,_⟩ := quota_count (routeSets p) (route_sets_le p) (Cuota.path_rule p hp) i
  have lo : stretches (routeSets p) i ≤ Nat.card (variableGraph (routeSets p)).support :=
    by omega
  exact packed_scale (by positivity) (by positivity) (by exact_mod_cast lo)
    (by exact_mod_cast b) (path_order_bound h3 hg p hp i)

end

end Multiplicidad.Inferior
