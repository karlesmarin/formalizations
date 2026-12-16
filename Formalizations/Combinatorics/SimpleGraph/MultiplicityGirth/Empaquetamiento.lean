/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Separación de las dos orientaciones y cota de empaquetamiento

Se parte de una distancia no negativa, simétrica y triangular, de la cota de cintura
para uno y dos tramos, y de estimaciones de medida para la banda y cada bola individual.
Se demuestra la exclusión de la banda, la disjunción por parejas, la desigualdad de área
y sus consecuencias para el orden. Para componentes distintas se puede usar distancia
truncada a g. La construcción del grafo y las estimaciones locales de medida son hipótesis
explícitas. No se presupone que una configuración que las cumpla sea hamiltoniana.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Huellas acd4fc5f, b0f9dbff, 4b2d06a1, ec8a6cca y dc6056f5.

## Main results

* `avoids_band`: Cada bola abierta evita la banda cerrada.
* `separation`: Las bolas de extremos ordenados son disjuntas.
* `packing`: Suma de cuadrados de los déficits con la franja diagonal.
* `order_bound`: Cota para el orden por Cauchy.
* `two_walks`: Cota F para dos recorridos en forma sin denominadores.
-/

@[expose] public section

namespace Multiplicidad.Empaquetamiento

open MeasureTheory
open scoped BigOperators

variable {X I : Type}

structure MetricData (X : Type) where
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

noncomputable def deficit (g l : ℝ) : ℝ := max 0 (g / 2 - l)

def band (D : MetricData X) (g : ℝ) : Set (X × X) :=
  {z | D.d z.1 z.2 ≤ g / 2}

def source (u v : I → X) (a : I × Bool) : X := if a.2 then v a.1 else u a.1

def disc (D : MetricData X) (g : ℝ) (u v : I → X) (l : I → ℝ) (a : I × Bool) :
    Set (X × X) :=
  {z | D.d (source u v a) z.1 + D.d (source v u a) z.2 < deficit g (l a.1)}

theorem inside {D : MetricData X} {g : ℝ} {u v : I → X} {l : I → ℝ}
    {a : I × Bool} {z : X × X} (hz : z ∈ disc D g u v l a) :
    D.d (source u v a) z.1 + D.d (source v u a) z.2 + l a.1 < g/2 := by
  have hn := add_nonneg (D.nonneg (source u v a) z.1) (D.nonneg (source v u a) z.2)
  change _ < max 0 (g/2 - l a.1) at hz
  rcases lt_max_iff.mp hz with h | h
  · exact False.elim ((not_lt_of_ge hn) h)
  · linarith

theorem oriented (D : MetricData X) (g : ℝ) (u v : I → X) (l : I → ℝ)
    (one : ∀ i, g ≤ l i + D.d (u i) (v i)) (a : I × Bool) :
    g ≤ l a.1 + D.d (source u v a) (source v u a) := by
  rcases a with ⟨i, _ | _⟩
  · exact one i
  · change g ≤ l i + D.d (v i) (u i)
    rw [D.symm]
    exact one i

theorem avoids_band (D : MetricData X) (g : ℝ) (u v : I → X) (l : I → ℝ)
    (one : ∀ i, g ≤ l i + D.d (u i) (v i)) (a : I × Bool) :
    Disjoint (disc D g u v l a) (band D g) := by
  apply Set.disjoint_left.mpr
  intro z hz hb
  have h := inside hz
  change D.d z.1 z.2 ≤ g / 2 at hb
  have h₁ := D.triangle (source u v a) z.1 (source v u a)
  have h₂ := D.triangle z.1 z.2 (source v u a)
  rw [D.symm z.2 (source v u a)] at h₂
  linarith [oriented D g u v l one a]

theorem separation (D : MetricData X) (g : ℝ) (u v : I → X) (l : I → ℝ)
    (hg : 0 ≤ g) (one : ∀ i, g ≤ l i + D.d (u i) (v i))
    (two : ∀ a b : I × Bool, a.1 ≠ b.1 → g ≤ l a.1 + l b.1 +
      D.d (source u v a) (source u v b) + D.d (source v u a) (source v u b)) :
    Pairwise (fun a b => Disjoint (disc D g u v l a) (disc D g u v l b)) := by
  intro a b hab
  have dist : g ≤ l a.1 + l b.1 + D.d (source u v a) (source u v b) +
      D.d (source v u a) (source v u b) := by
    by_cases h : a.1 = b.1
    · rcases a with ⟨i, e⟩
      rcases b with ⟨j, f⟩
      change i = j at h
      subst j
      cases e <;> cases f
      · exact False.elim (hab rfl)
      · change g ≤ l i + l i + D.d (u i) (v i) + D.d (v i) (u i)
        rw [D.symm (v i) (u i)]
        linarith [one i]
      · change g ≤ l i + l i + D.d (v i) (u i) + D.d (u i) (v i)
        rw [D.symm (v i) (u i)]
        linarith [one i]
      · exact False.elim (hab rfl)
    · exact two a b h
  apply Set.disjoint_left.mpr
  intro z ha hb
  have h₁ := D.triangle (source u v a) z.1 (source u v b)
  have h₂ := D.triangle (source v u a) z.2 (source v u b)
  rw [D.symm z.1] at h₁
  rw [D.symm z.2] at h₂
  linarith [inside ha, inside hb]

/-- Si se dispone del área exterior exacta, se conserva en esta primera cota. -/
theorem exterior_area [Fintype I] [MeasurableSpace (X × X)]
    (μ : Measure (X × X)) [IsFiniteMeasure μ]
    (D : MetricData X) (g : ℝ) (u v : I → X) (l : I → ℝ)
    (hg : 0 ≤ g) (one : ∀ i, g ≤ l i + D.d (u i) (v i))
    (two : ∀ a b : I × Bool, a.1 ≠ b.1 → g ≤ l a.1 + l b.1 +
      D.d (source u v a) (source u v b) + D.d (source v u a) (source v u b))
    (meas : ∀ a, MeasurableSet (disc D g u v l a))
    (vol : ∀ a, 2 * deficit g (l a.1)^2 ≤ μ.real (disc D g u v l a)) :
    4 * (∑ i, deficit g (l i)^2) ≤ μ.real ((band D g)ᶜ) := by
  have sub : (⋃ a, disc D g u v l a) ⊆ (band D g)ᶜ := by
    intro z hz
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hz
    exact fun hb => Set.disjoint_left.mp (avoids_band D g u v l one a) ha hb
  have h := measureReal_mono (μ := μ) sub
  rw [measureReal_iUnion_fintype (separation D g u v l hg one two) meas] at h
  have est := Finset.sum_le_sum (s := Finset.univ) (fun a _ => vol a)
  apply le_trans _ (le_trans est h)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

theorem packing [Fintype I] [MeasurableSpace (X × X)]
    (μ : Measure (X × X)) [IsFiniteMeasure μ]
    (D : MetricData X) (g m : ℝ) (l : I → ℝ)
    (total : μ.real Set.univ = m*m)
    (band_meas : MeasurableSet (band D g))
    (band_area : m*g ≤ μ.real (band D g))
    (outside : 4 * (∑ i, deficit g (l i)^2) ≤ μ.real ((band D g)ᶜ)) :
    4 * (∑ i, deficit g (l i)^2) ≤ m*(m-g) := by
  have add := measureReal_union (μ := μ) (disjoint_compl_left (a := band D g)) band_meas
  rw [Set.compl_union_self, total] at add
  linarith

theorem cauchy [Fintype I] (f : I → ℝ) :
    (∑ i, f i)^2 ≤ (Fintype.card I : ℝ) * (∑ i, (f i)^2) := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ)) f

theorem order_bound [Fintype I] (g m n v : ℝ) (l : I → ℝ)
    (count : v - (Fintype.card I : ℝ) + ∑ i, l i ≤ n)
    (area : 4 * (∑ i, deficit g (l i)^2) ≤ m*(m-g)) :
    v - (Fintype.card I : ℝ) + (Fintype.card I : ℝ)*g/2 -
      Real.sqrt ((Fintype.card I : ℝ)*m*(m-g))/2 ≤ n := by
  let q := (Fintype.card I : ℝ)
  let a := fun i => deficit g (l i)
  have hs : (∑ i, a i)^2 ≤ q * (∑ i, (a i)^2) := cauchy a
  change 4 * (∑ i, (a i)^2) ≤ m*(m-g) at area
  have q0 : 0 ≤ q := by unfold q; positivity
  have hb : (2 * ∑ i, a i)^2 ≤ q*m*(m-g) := by
    nlinarith only [hs, mul_le_mul_of_nonneg_left area q0]
  have h := Real.le_sqrt_of_sq_le hb
  have h₁ : ∀ i, g/2-l i ≤ a i := fun i => le_max_right _ _
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h₂
  dsimp only [q] at h
  linarith

theorem two_walks [Fintype I] (g r p n : ℝ) (l : I → ℝ) (hg : 0 < g)
    (card : (Fintype.card I : ℝ) = r-p)
    (count : n = r+p+∑ i, l i)
    (area : 4 * (∑ i, deficit g (l i)^2) ≤ (2*r)*(2*r-g)) :
    3*g^2*(r-p) ≤ 8*g*(n-2*r-p)+16*r^2 := by
  let a := fun i => deficit g (l i)
  have step : ∀ i, 3*g^2 ≤ 8*g*l i + 16*(a i)^2 := by
    intro i
    have low : g/2-l i ≤ a i := le_max_right _ _
    nlinarith only [mul_le_mul_of_nonneg_left low hg.le, sq_nonneg (4*a i-g)]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at sum
  change 4 * (∑ i, (a i)^2) ≤ (2*r)*(2*r-g) at area
  rw [count]
  linarith

end Multiplicidad.Empaquetamiento
