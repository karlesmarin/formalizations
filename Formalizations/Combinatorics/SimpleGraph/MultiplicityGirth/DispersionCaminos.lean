/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ErrorCentros
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RangoCentros
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OmisionesCuadraticas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EmpaquetamientoExacto

/-!
# Orden inferior de una familia sin hipótesis de dispersión

Para una familia no vacía de a lo sumo dieciocho caminos hamiltonianos
de extremos fijos se usa el ambiente de orden n ≤ g² y cintura al menos g.
Suponiendo m ≥ 3g para la parte variable y g ≥ 10¹² se deduce el orden
inferior 3g² ≤ 4n+49g√g. Los dos recuentos se aplican al ambiente, por
acordes, y al soporte de la parte variable, por centros. Se demuestra
también m ≤ 8g y b ≤ 4096. Se emplea el empaquetamiento finito demostrado
para cada fila. No se requiere la cota externa de grafos dispersos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Enlace de los recuentos con la estimación del error del Teorema 9, manteniendo el umbral original.

## Main results

* `order_from_paths`: Recuento, empaquetamiento y cota inferior de orden sin estimaciones de dispersión externas.
-/

@[expose] public section

namespace Multiplicidad.Dispersion

open SimpleGraph Multiplicidad.Betti Multiplicidad.Inferior Multiplicidad.Cuota
open scoped ENat Classical

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
variable {G : SimpleGraph V} {u v : V} {g : Nat}

theorem order_from_paths (p : ι → G.Walk u v) (hp : ∀ i, (p i).IsHamiltonian)
    (i : ι) (few : Fintype.card ι ≤ 18) (hg : (g : ℕ∞) ≤ G.egirth)
    (lg : 10^12 ≤ g) (quad : Nat.card V ≤ g^2)
    (enough : 3*g ≤ Nat.card (variableGraph (routeSets p)).edgeSet) :
    let H := variableGraph (routeSets p)
    Nat.card H.edgeSet ≤ 8*g ∧ betti H ≤ 4096 ∧
      3*(g : ℝ)^2 ≤ 4*(Nat.card V : ℝ) + 49*g*Real.sqrt g := by
  intro H
  have large : 72 ≤ g := by omega
  have gir : (g : ℕ∞) ≤ H.egirth := (join_girth _ (route_sets_le p) hg).2
  obtain ⟨c,cap,bnd⟩ := sparse_cover gir large (variable_no_bridge p hp)
  have chord : (Nat.card H.edgeSet)^2 ≤ 700^2*g^3 :=
    variable_square p hp i few hg large quad
  obtain ⟨_,vm,quota⟩ := quota_count (routeSets p) (route_sets_le p) (path_rule p hp) i
  have centers : c*g ≤ 5*Nat.card H.edgeSet := cap.trans (Nat.mul_le_mul_left 5 vm)
  have packing := path_packed (by omega : 3 ≤ g) hg p hp i
  have result := order_centers (g := g) (n := Nat.card V) (m := Nat.card H.edgeSet)
    (b := betti H) (q := stretches (routeSets p) i) (c := c)
    (by exact_mod_cast lg) (by exact_mod_cast quad) (by exact_mod_cast enough)
    (by positivity) (by exact_mod_cast chord) (by exact_mod_cast centers)
    (by exact_mod_cast bnd) (by exact_mod_cast quota) packing
  exact ⟨by exact_mod_cast result.1,by exact_mod_cast result.2.1,result.2.2⟩

end Multiplicidad.Dispersion
