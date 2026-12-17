/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIV90Bridge
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorization.Basic

/- Lean draft for V484. Uses the names of the supplied bridge.
   Coordinates in order 4, L, H. Matrices act on columns of row values.
   No density statement is a field of Counts. -/
@[expose] public section
noncomputable section
namespace DucciIV90Finite
open DucciIV90Bridge DucciIVProp90 DucciPrimeDensity
open scoped Classical

abbrev Vec := Fin 14 → ℤ
abbrev Tag (k : ℕ) := Option ((Fin k × Fin k) ⊕ (Fin k × Fin k × Fin k))

def binaryTerm (r j : ℕ) : ℝ := ((1 : ℝ)/2)^(j+3) * (C r (j+3) : ℝ)
def oddTerm (l : ℝ) (s b j : ℕ) : ℝ :=
  (l-1)/l^(j+1) * (1/l^(s*(b+1+j)))

def weight (r k : ℕ) : Tag k → ℝ
  | Option.none => 3/24
  | Option.some (.inl (j,h)) =>
      2 * binaryTerm 6 j * (1/59049) * oddTerm 5 6 0 h / 24
  | Option.some (.inr (j,i,h)) =>
      binaryTerm r j * oddTerm 3 14 1 i * oddTerm 5 14 0 h / 24

theorem total (r k : ℕ) : (∑ t : Tag k, weight r k t) = box r k := by
  have B (s : ℕ) : binary s k = ∑ j : Fin k, binaryTerm s j := by
    exact (Fin.sum_univ_eq_sum_range (binaryTerm s) k).symm
  have O (l : ℝ) (s b : ℕ) : oddPart l s b k = ∑ j : Fin k, oddTerm l s b j := by
    exact (Fin.sum_univ_eq_sum_range (oddTerm l s b) k).symm
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, weight, box, B, O]
  have two :
      (∑ j : Fin k, ∑ h : Fin k,
        2 * binaryTerm 6 j * (1/59049) * oddTerm 5 6 0 h / 24) =
        2 * (∑ j : Fin k, binaryTerm 6 j) * (1/59049) *
          (∑ h : Fin k, oddTerm 5 6 0 h) / 24 := by
    simp only [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  have one :
      (∑ j : Fin k, ∑ i : Fin k, ∑ h : Fin k,
        binaryTerm r j * oddTerm 3 14 1 i * oddTerm 5 14 0 h / 24) =
        (∑ j : Fin k, binaryTerm r j) * (∑ i : Fin k, oddTerm 3 14 1 i) *
          (∑ h : Fin k, oddTerm 5 14 0 h) / 24 := by
    simp only [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [two, one]
  ring

variable {G : Type*} [Group G] [Fintype G]

/-- u is represented in [1,M). x is the exponent of the radical cocycle
    relative to positive M-th roots. A is the action on the basis. -/
structure Data (G : Type*) where
  u : G → ℕ
  x : G → Vec
  A : ℕ → Matrix (Fin 14) (Fin 14) ℤ
  frob : ℕ → G

def lifted (a : Data G) (g : G) : Vec :=
  let u := a.u g
  let A := a.A (u % 45)
  let x := a.x g
  if u % 45 = 1 then x else
    fun i => (u : ℤ)^2 * x i + (u : ℤ) * (A.mulVec x) i + (A.mulVec (A.mulVec x)) i

def zeroAt (q e : ℕ) (y : Vec) : Prop := ∀ i, (q : ℤ)^e ∣ y i

/-- At height t the common leading bit is 0 on 4 and 1 on L (or L,H). -/
def binOK (r m : ℕ) (y : Vec) : Prop :=
  (∀ i : Fin 14, i.val < r → (2 : ℤ)^m ∣ y i) ∨
    ∃ t : ℕ, 2 ≤ t ∧ t < m ∧ ∀ i : Fin 14, i.val < r →
      (2 : ℤ)^(m-t+1) ∣ y i - (if i.val = 0 then 0 else (2 : ℤ)^(m-t))

def v (q u : ℕ) : ℕ := (u-1).factorization q

/-- Rejected elements are also tagged none. They do not contribute to any mass. -/
def label (k u : ℕ) : Tag k :=
  let j := v 2 u - 3
  let i := v 3 u - 2
  let h := v 5 u - 1
  if hj : j < k then
    if hh : h < k then
      if u % 45 = 16 ∨ u % 45 = 31 then some (.inl (⟨j,hj⟩,⟨h,hh⟩))
      else if u % 45 = 1 then
        if hi : i < k then some (.inr (⟨j,hj⟩,⟨i,hi⟩,⟨h,hh⟩)) else none
      else none
    else none
  else none

def good (r k : ℕ) (a : Data G) (g : G) : Prop :=
  let u := a.u g
  let y := lifted a g
  match label k u with
  | Option.none => u % 45 = 14 ∨ u % 45 = 29 ∨ u % 45 = 44
  | Option.some (.inl (_, _)) =>
    3 ≤ v 2 u ∧ binOK r (v 2 u) y ∧ zeroAt 3 2 y ∧ zeroAt 5 (v 5 u) y
  | Option.some (.inr (_, _, _)) =>
    3 ≤ v 2 u ∧ binOK r (v 2 u) y ∧ zeroAt 3 (v 3 u) y ∧ zeroAt 5 (v 5 u) y

def mass (P : G → Prop) : ℝ :=
  (∑ g : G, if P g then (1 : ℝ) else 0) / Fintype.card G

def Counts (r k : ℕ) (a : Data G) : Prop :=
  ∀ t : Tag k, mass (fun g => label k (a.u g) = t ∧ good r k a g) = weight r k t

omit [Group G] in
theorem mass_good {r k : ℕ} {a : Data G} (h : Counts r k a) :
    mass (good r k a) = box r k := by
  rw [← total]
  unfold Counts at h
  simp_rw [← h]
  unfold mass
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : good r k a g <;> simp [hg]

def Stable (P : G → Prop) : Prop := ∀ g h : G, P (h*g*h⁻¹) ↔ P g
def event (a : Data G) (P : G → Prop) (p : ℕ) : Prop :=
  p.Prime ∧ p.Coprime 30 ∧ P (a.frob p)

/-- The only analytic input, for arbitrary unions of conjugacy classes. -/
def Cheb (a : Data G) : Prop :=
  ∀ P : G → Prop, Stable P → Has (event a P) (mass P)

theorem finiteLevel {r k : ℕ} (a : Data G) (hc : Cheb a)
    (hs : Stable (good r k a)) (hn : Counts r k a) :
    Has (event a (good r k a)) (box r k) := by
  rw [← mass_good hn]
  exact hc _ hs

def makeCut {E : ℕ → Prop} {r : ℕ} (K : ℕ → Type)
    [∀ k, Group (K k)] [∀ k, Fintype (K k)] (a : ∀ k, Data (K k))
    (hc : ∀ k, Cheb (a k)) (hs : ∀ k, Stable (good r k (a k)))
    (hn : ∀ k, Counts r k (a k))
    (hi : ∀ k p, event (a k) (good r k (a k)) p → E p)
    (ho : ∀ k p, p.Prime → E p → ¬ event (a k) (good r k (a k)) p → omitted k p) :
    Cut E r where
  Q k := event (a k) (good r k (a k))
  finiteLevel k := finiteLevel (a k) (hc k) (hs k) (hn k)
  inside := hi
  outside := ho

end DucciIV90Finite
