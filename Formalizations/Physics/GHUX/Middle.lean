/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.EigenGram
public import Formalizations.Physics.GHUX.TriangularChart

/-!
# Criterion for three ordered positive ratios

The extreme constraints on the squares of slopes are imposed one by one, which avoids ordering the
chosen triple. Besides the product, the central repetition conditions are imposed. Their
equivalence with the existence of a Gram chart is proved.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

open scoped ComplexOrder

variable {l : Bool} {r : Fin 3 → ℝ} {a b c u v w : ℂ}

def Fits (r : Fin 3 → ℝ) (a : ℂ) := r 2 ≤ ‖a‖^2 ∧ ‖a‖^2 ≤ r 0

structure Candidate (l : Bool) (r : Fin 3 → ℝ) (a b c : ℂ) : Prop where
  alpha : Allowed l a
  beta : Allowed l b
  gamma : Allowed l c
  fitA : Fits r a
  fitB : Fits r b
  fitC : Fits r c
  product : ‖a‖^2 * ‖b‖^2 * ‖c‖^2 = r 0 * r 1 * r 2
  ab : a = b → ‖a‖^2 = r 1
  ac : a = c → ‖a‖^2 = r 1
  bc : b = c → ‖b‖^2 = r 1
  all : a = b → b = c → ∀ i, r i = ‖a‖^2

def Criterion (l : Bool) (r : Fin 3 → ℝ) := ∃ a b c, Candidate l r a b c

variable {T J : M3} {d : Fin 3 → ℂ}

private theorem extremes (hd : Antitone r) (hj : J.det ≠ 0)
    (he : J*T = diagonal d * J) (hg : Tᴴ*T = realDiag r) (i : Fin 3) : Fits r (d i) := by
  obtain ⟨v,_,hv,hv'⟩ := eigen_column hj he i
  exact supported_bounds hg hv' hv fun j _ => ⟨hd (by omega : j ≤ 2),hd (Fin.zero_le j)⟩

private theorem central (hd : Antitone r) (hj : J.det ≠ 0)
    (he : J*T = diagonal d * J) (hg : Tᴴ*T = realDiag r)
    {i j : Fin 3} (hne : i ≠ j) (hh : d i = d j) : ‖d i‖^2 = r 1 := by
  obtain ⟨v,hv,hv0,hev⟩ := eigen_cancel hj he hne hh 0
  obtain ⟨w,hw,hw2,hew⟩ := eigen_cancel hj he hne hh 2
  have ha (k : Fin 3) (hk : v k ≠ 0) : r 2 ≤ r k ∧ r k ≤ r 1 := by
    have hu : k ≠ 0 := by intro hz; exact hk (hz ▸ hv0)
    exact ⟨hd (by omega : k ≤ 2),hd (by omega : 1 ≤ k)⟩
  have hb (k : Fin 3) (hk : w k ≠ 0) : r 1 ≤ r k ∧ r k ≤ r 0 := by
    have hu : k ≠ 2 := by intro hz; exact hk (hz ▸ hw2)
    exact ⟨hd (by omega : k ≤ 1),hd (Fin.zero_le k)⟩
  exact (supported_bounds hg hev hv ha).2.antisymm (supported_bounds hg hew hw hb).1

theorem chart_criterion (hd : Antitone r) {k : Fin 3 → Fin 4} (h : Chart l k r) :
    Criterion l r := by
  obtain ⟨M,D,hj,he,hg⟩ := h
  let d := slope l ∘ k
  have hp := determinant_law hj he hg
  rw [Fin.prod_univ_three,Fin.prod_univ_three] at hp
  have hx := extremes hd hj he hg
  refine ⟨d 0,d 1,d 2,⟨k 0,rfl⟩,⟨k 1,rfl⟩,⟨k 2,rfl⟩,hx _,hx _,hx _,hp,?_,?_,?_,?_⟩
  · exact central hd hj he hg (by decide : (0 : Fin 3) ≠ 1)
  · exact central hd hj he hg (by decide : (0 : Fin 3) ≠ 2)
  · exact central hd hj he hg (by decide : (1 : Fin 3) ≠ 2)
  · intro h1 h2
    apply constant_slope hj he hg
    intro i
    change d i = d 0
    fin_cases i
    · rfl
    · exact h1.symm
    · exact (h1.trans h2).symm

private theorem double_case (hr : ∀ i, 0 < r i) (ha : Allowed l a) (hb : Allowed l b)
    (hf : Fits r a) (hm : ‖a‖^2 = r 1)
    (hp : ‖a‖^2 * ‖a‖^2 * ‖b‖^2 = r 0 * r 1 * r 2)
    (hne : a ≠ b) : ∃ k, Chart l k r := by
  apply two_equal hr ha hb hf hm _ hne
  apply mul_left_cancel₀ (hr 1).ne'
  rw [← hm]
  exact (by ring : ‖a‖^2 * (‖a‖^2 * ‖b‖^2) = ‖a‖^2 * ‖a‖^2 * ‖b‖^2).trans
    (hp.trans (by rw [hm]; ring))

theorem criterion_chart (hr : ∀ i, 0 < r i) (h : Criterion l r) :
    ∃ k, Chart l k r := by
  obtain ⟨p,q,z,hc⟩ := h
  by_cases ha : p=q
  · subst q
    by_cases hz : p=z
    · exact three_equal hc.alpha (hc.all rfl hz)
    exact double_case hr hc.alpha hc.gamma hc.fitA (hc.ab rfl) hc.product hz
  by_cases hb : p=z
  · subst z
    exact double_case hr hc.alpha hc.beta hc.fitA (hc.ac rfl)
      (Eq.trans (by ring) hc.product) ha
  by_cases hz : q=z
  · subst z
    exact double_case hr hc.beta hc.alpha hc.fitB (hc.bc rfl)
      (Eq.trans (by ring) hc.product) (Ne.symm ha)
  exact three_different hr hc.alpha hc.beta hc.gamma hc.fitA hc.fitB hc.fitC
    hc.product ha hb hz

end GHUX.Boundary
