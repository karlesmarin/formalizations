/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVProp90
public import Formalizations.Dynamics.Ducci.DucciTail

/-!
# Ducci IV: the density box at length 90

Partial sums `box r k` of the density box of Proposition 90 and their rational limit `value r`.
-/

@[expose] public section
noncomputable section
namespace DucciIV90Bridge
open DucciIVProp90 DucciPrimeDensity Filter
open scoped Topology

def binary (r k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, ((1 : ℝ) / 2) ^ (j + 3) * (C r (j + 3) : ℝ)

def oddPart (l : ℝ) (s b k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (l - 1) / l ^ (j + 1) * (1 / l ^ (s * (b + 1 + j)))

/-- The box includes the three negative classes in full. At 16 and 31
    the 3-adic factor is constant. Only class 1 depends on r. -/
def box (r k : ℕ) : ℝ :=
  (3 + 2 * binary 6 k * (1 / 59049) * oddPart 5 6 0 k +
    binary r k * oddPart 3 14 1 k * oddPart 5 14 0 k) / 24

def value (r : ℕ) : ℚ := (3 + 2 * Drat 6 / U + Drat r / V) / 24

theorem box_limit (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (box r) atTop (𝓝 (value r : ℝ)) := by
  have hb (s : ℕ) (hs : 1 ≤ s) :
      Tendsto (binary s) atTop (𝓝 (Drat s : ℝ)) :=
    (D_hasSum s hs).tendsto_sum_nat
  have ho (l : ℝ) (hl : 1 < l) (s b : ℕ) :
      Tendsto (oddPart l s b) atTop (𝓝 ((l-1)/(l^(s*b)*(l^(s+1)-1)))) :=
    (mean_hasSum l hl s b).tendsto_sum_nat
  have ha := (((hb 6 (by decide)).const_mul 2).mul_const (1 / 59049)).mul
    (ho 5 (by norm_num) 6 0)
  have hc := ((hb r hr).mul (ho 3 (by norm_num) 14 1)).mul (ho 5 (by norm_num) 14 0)
  have h := ((ha.const_add 3).add hc).div_const 24
  have e : ((value r : ℚ) : ℝ) =
      (3 + 2 * (Drat 6 : ℝ) * (1 / 59049) * ((5 - 1) / (5 ^ (6 * 0) * (5 ^ (6 + 1) - 1))) +
        (Drat r : ℝ) * ((3 - 1) / (3 ^ (14 * 1) * (3 ^ (14 + 1) - 1))) *
          ((5 - 1) / (5 ^ (14 * 0) * (5 ^ (14 + 1) - 1)))) / 24 := by
    simp only [value, U, V]
    push_cast
    norm_num
    ring
  rw [e]
  exact h

def omitted (k p : ℕ) : Prop :=
  p ≡ 1 [MOD 2^(k+3)] ∨ p ≡ 1 [MOD 3^(k+2)] ∨ p ≡ 1 [MOD 5^(k+1)]

/-- Q is the finite Frobenius event. The hypotheses do not use the
    density of E. Exclude ramified primes in both E and Q. -/
structure Cut (E : ℕ → Prop) (r : ℕ) where
  Q : ℕ → ℕ → Prop
  finiteLevel : ∀ k, Has (Q k) (box r k)
  inside : ∀ k p, Q k p → E p
  outside : ∀ k p, p.Prime → E p → ¬ Q k p → omitted k p

theorem identify {E : ℕ → Prop} {r : ℕ} (hr : 1 ≤ r) (cut : Cut E r)
    (tail : ∃ t : ℕ → ℝ, (∀ k, Has (omitted k) (t k)) ∧
      ∀ k, t k ≤ DucciTail.bound 90 (k+1)) :
    Has E (value r : ℝ) := by
  obtain ⟨t, ht, hbound⟩ := tail
  obtain ⟨L, hL, h⟩ := DucciTail.density 90 E cut.Q omitted (box r) t
    cut.finiteLevel ht hbound cut.inside cut.outside
  have hz : Tendsto (fun k : ℕ => DucciTail.bound 90 (k+1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (DucciTail.vanishes 90)
  have hzero : Tendsto (fun k => L - box r k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun k => (h k).1) (fun k => (h k).2)
  have eq : L - (value r : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.sub (box_limit r hr)) hzero
  rwa [← sub_eq_zero.mp eq]

theorem both {proper full : ℕ → Prop} (hp : Cut proper 8) (hf : Cut full 14)
    (tail : ∃ t : ℕ → ℝ, (∀ k, Has (omitted k) (t k)) ∧
      ∀ k, t k ≤ DucciTail.bound 90 (k+1)) :
    Has proper (Delta : ℝ) ∧ Has full (P90 : ℝ) :=
  ⟨identify (by decide : 1 ≤ 8) hp tail, identify (by decide : 1 ≤ 14) hf tail⟩

end DucciIV90Bridge
