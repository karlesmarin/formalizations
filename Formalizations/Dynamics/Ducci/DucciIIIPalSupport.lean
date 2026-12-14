/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIIIProjection
public import Mathlib.Data.Finset.Card

/-!
# Ducci III: the growth bound for the dyadic profile

For `d ∣ n`, reduction modulo `d` sends the set of realised shifts at length `n` into the set at
length `d`, and its fibres have `n / d` elements. Hence the number of realised shifts at length `n`
is at most `n / d` times the number at length `d`. For lengths `2 ^ i` and `2 ^ (i + 1)`: if the
numbers of realised shifts are `2 ^ s` and `2 ^ t`, then `t ≤ s + 1`. This is the necessity of the
first condition of the classification of the dyadic words; the sufficiency, the exclusion of the
words `1^j 2` and `2 1^j 2`, the signs and the equivalence with positive density are not formalized
here.

## Main results

* `DucciIIIPalSupport.ncard_B_le`: the realised shifts at length `n` are at most `n / d` times those at length `d ∣ n`
* `DucciIIIPalSupport.ncard_B_double_le`: doubling the length at most doubles the number of realised shifts
* `DucciIIIPalSupport.exponent_le_succ`: sizes `2 ^ s` at length `2 ^ i` and `2 ^ t` at length `2 ^ (i + 1)` give `t ≤ s + 1`

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; Theorem `thm:palsoporte`.
-/

@[expose] public section

namespace DucciIIIPalSupport

open DucciRadical DucciIIIProjection

variable {p d n : ℕ}

theorem ncard_B_le [NeZero p] [NeZero d] [NeZero n] (hd : d ∣ n) :
    (B p n).ncard ≤ (n / d) * (B p d).ncard := by
  classical
  let f : Fin n → Fin d := fun j => ⟨j.val % d, Nat.mod_lt _ (NeZero.pos d)⟩
  have hfin : (B p n).Finite := Set.toFinite _
  have hfd : (B p d).Finite := Set.toFinite _
  have himg : (hfin.toFinset.image f) ⊆ hfd.toFinset := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    simpa using mem_B_proj hd (by simpa using hj)
  have key := Finset.card_le_mul_card_image (f := f) hfin.toFinset (n / d) ?_
  · calc (B p n).ncard = hfin.toFinset.card := (Set.ncard_eq_toFinset_card _ hfin)
      _ ≤ (n / d) * (hfin.toFinset.image f).card := key
      _ ≤ (n / d) * hfd.toFinset.card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)
      _ = (n / d) * (B p d).ncard := by rw [Set.ncard_eq_toFinset_card _ hfd]
  · intro a _
    refine (Finset.card_le_card_of_injOn (fun x : Fin n => x.val / d) (t := Finset.range (n / d))
      ?_ ?_).trans (by simp)
    · intro x _
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.div_lt_div_of_lt_of_dvd hd x.isLt
    · intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hm : x.val % d = y.val % d := by
        have := congrArg Fin.val (hx'.trans hy'.symm)
        simpa [f] using this
      apply Fin.ext
      have h1 := Nat.mod_add_div x.val d
      have h2 := Nat.mod_add_div y.val d
      simp only at hxy
      rw [← h1, ← h2, hm, hxy]

/-- The doubling bound: `|B p (2 d)| ≤ 2 |B p d|`. -/
theorem ncard_B_double_le [NeZero p] [NeZero d] [NeZero (2 * d)] :
    (B p (2 * d)).ncard ≤ 2 * (B p d).ncard := by
  have h := ncard_B_le (p := p) (d := d) (n := 2 * d) (dvd_mul_left d 2)
  rwa [Nat.mul_div_cancel _ (NeZero.pos d)] at h

/-- Necessity of condition 1: if `|B p (2^i)| = 2^s` and `|B p (2^(i+1))| = 2^t`, then
`t ≤ s + 1`. -/
theorem exponent_le_succ [NeZero p] {i s t : ℕ} (hs : (B p (2 ^ i)).ncard = 2 ^ s)
    (ht : (B p (2 ^ (i + 1))).ncard = 2 ^ t) : t ≤ s + 1 := by
  have : NeZero (2 ^ i) := ⟨pow_ne_zero _ two_ne_zero⟩
  have : NeZero (2 ^ (i + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have h := ncard_B_double_le (p := p) (d := 2 ^ i)
  rw [← pow_succ', hs, ht, ← pow_succ'] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

end DucciIIIPalSupport
