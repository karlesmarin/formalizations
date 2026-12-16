/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EnlacesNulos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SeparacionNulos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AreaPuertos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MuchasDiferencias

/-!
# Empaquetamiento de todos los enlaces y cierre del caso r≥g

Para cualquier pareja hamiltoniana en un grafo simple de
cintura al menos g≥3 se verifican ambas desigualdades en el grafo
de puertos, incluyendo los enlaces nulos y los casos mixtos.
La desigualdad de área en escala entera implica la cota F del
artículo. Con el recuento elemental de Moore queda probada la cota
inferior de orden para cada pareja con r≥g. El caso r<g requiere la
obstrucción de paridad, que aquí no se usa.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cierre de la rama de muchas diferencias sin hipótesis de empaquetamiento ni regularidad.

## Main results

* `Links.two`: Desigualdad de dos enlaces en orientaciones arbitrarias.
* `Links.pack`: Empaquetamiento de todos los enlaces positivos y nulos.
* `Duo.packed`: Cota F deducida para toda pareja de filas.
* `Duo.many`: Cota inferior de orden del teorema para r≥g.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Puertos
open scoped ENat Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {G : SimpleGraph V}
variable {g p : Nat} {D : Duo G p} (T : Links D I)

theorem Links.one (gir : (g : ℕ∞) ≤ G.egirth) (a : I ⊕ D.zeros) (i : Bool)
    {d : Nat} (h : Reach D.K (T.tip a i) (T.tip a (!i)) d) : 8*g ≤ 8*T.len a + d := by
  cases a with
  | inl a => exact (T.R a).one i D.sub gir (project_reach h)
  | inr z =>
    change 8*g ≤ 8*0+d
    rw [Nat.mul_zero,zero_add]
    exact distinct_ports (gir.trans (egirth_anti D.sub)) h

theorem Links.two (gir : (g : ℕ∞) ≤ G.egirth) (a b : I ⊕ D.zeros) (ne : a ≠ b)
    (i j : Bool) {d f : Nat} (h : Reach D.K (T.tip a i) (T.tip b j) d)
    (k : Reach D.K (T.tip a (!i)) (T.tip b (!j)) f) :
    8*g ≤ 8*T.len a + 8*T.len b + d + f := by
  rcases a with a|x <;> rcases b with b|y
  · have ab : a ≠ b := fun h => ne (congrArg Sum.inl h)
    exact (T.R a).two (T.R b) i j (T.dis a b ab) D.sub gir (project_reach h) (project_reach k)
  · have s := (T.R a).one i D.sub gir ((project_reach h).trans (project_reach k).symm)
    change 8*g ≤ 8*(T.R a).body.card + 8*0+d+f
    omega
  · have s := (T.R b).one j D.sub gir ((project_reach h).symm.trans (project_reach k))
    change 8*g ≤ 8*0 + 8*(T.R b).body.card+d+f
    omega
  · have xy : x.val ≠ y.val := fun h => ne (congrArg Sum.inr (Subtype.ext h))
    have s := two_ports (gir.trans (egirth_anti D.sub)) xy h k
    change 8*g ≤ 8*0+8*0+d+f
    omega

def Links.tested (gir : (g : ℕ∞) ≤ G.egirth) : Tested D.K (I ⊕ D.zeros) g :=
  ⟨T.len,T.tip,T.live,T.one gir,T.two gir⟩

theorem Links.pack (hg : 3 ≤ g) (gir : (g : ℕ∞) ≤ G.egirth) :
    (∑ i, (g-2*T.len i)^2) + 2*D.r*g ≤ 2*D.r*(2*D.r) := by
  have area := (T.tested gir).area (D.K_girth gir) hg D.K_bridgeless
  dsimp only [Links.tested] at area
  rwa [D.K_size] at area

theorem Duo.packed (D : Duo G p) (hg : 3 ≤ g) (gir : (g : ℕ∞) ≤ G.egirth) :
    16*D.r*g + 8*p*g + 3*g*g*D.r ≤ 8*Nat.card V*g + 16*D.r*D.r + 3*g*g*p := by
  obtain ⟨I,fin,⟨U⟩⟩ := D.links
  exact packed_polynomial U.len U.total_count U.total_length (U.pack hg gir)

theorem Duo.many (D : Duo G p) (hg : 3 ≤ g) (gir : (g : ℕ∞) ≤ G.egirth)
    (many : g ≤ D.r) : value g p ≤ Nat.card V := by
  have mode := D.mode
  rcases Nat.lt_or_ge (2*D.r) (Nat.card V+2*p) with sparse|dense
  · exact many_sparse hg (by omega) many sparse (D.packed hg gir)
  exact D.dense hg gir dense

end

end Multiplicidad.Pareja
