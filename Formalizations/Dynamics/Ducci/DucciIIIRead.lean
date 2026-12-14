/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Ducci III: reading the l-adic valuation of an order from a residue exponent

If `y ^ (ℓ ^ k * t) = 1` and `y ^ t = g ^ c` with `g` of order `ℓ ^ k`, `ℓ` prime and `ℓ ∤ t`, then
the `ℓ`-adic valuation of the order of `y` is `k - min (k, v_ℓ c)`, where the truncated valuation is
`v_ℓ (gcd (ℓ ^ k, c))`. Over a finite family the maximum of these valuations is `k` minus the
minimum of the truncated valuations. This is the group-theoretic core of the reading of the orders;
the identification of the exponents with the entries of the Frobenius coordinates, the exceptional
case at `2` and the conjugation invariance are not formalized here.

## Main results

* `DucciIIIRead.val_order`: the valuation of the order of `y` is `k - min (k, v_ℓ c)`
* `DucciIIIRead.sup_val_order`: the maximum over a finite family is `k` minus the minimum truncated valuation
* `DucciIIIRead.tv_eq`: the truncated valuation is `min (k, v_ℓ c)` for `c ≠ 0`

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; Lemma `lem:read`.
-/

@[expose] public section

namespace DucciIIIRead

/-- The truncated valuation `min (k, v_ℓ c)`, with `v_ℓ 0 = ∞`. -/
def tv (ℓ k c : ℕ) : ℕ := (Nat.gcd (ℓ ^ k) c).factorization ℓ

theorem tv_le (ℓ k c : ℕ) (hℓ : ℓ.Prime) : tv ℓ k c ≤ k := by
  unfold tv
  have h : Nat.gcd (ℓ ^ k) c ∣ ℓ ^ k := Nat.gcd_dvd_left _ _
  have := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hℓ.pos k)).ne'
    (pow_pos hℓ.pos k).ne').mpr h ℓ
  simpa [hℓ.factorization_pow] using this

theorem tv_eq (ℓ k c : ℕ) (hℓ : ℓ.Prime) (hc : c ≠ 0) :
    tv ℓ k c = min k (c.factorization ℓ) := by
  unfold tv
  rw [Nat.factorization_gcd (pow_pos hℓ.pos k).ne' hc, Finsupp.inf_apply,
    hℓ.factorization_pow]
  simp

theorem tv_zero (ℓ k : ℕ) (hℓ : ℓ.Prime) : tv ℓ k 0 = k := by
  simp [tv, hℓ.factorization_pow]

variable {G : Type*} [Group G]

/-- Core of `eq:t`: if `y ^ t = g ^ c` with `g` of order `ℓ ^ k`, `ℓ ∤ t` and `y ^ (ℓ ^ k * t) = 1`,
then `v_ℓ (orderOf y) = k - min (k, v_ℓ c)`. -/
theorem val_order {ℓ k t c : ℕ} {y g : G} (hℓ : ℓ.Prime) (ht : ¬ ℓ ∣ t)
    (hy : y ^ (ℓ ^ k * t) = 1) (hg : orderOf g = ℓ ^ k) (h : y ^ t = g ^ c) :
    (orderOf y).factorization ℓ = k - tv ℓ k c := by
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (dvd_zero ℓ)
  have hpos : 0 < orderOf y := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨ℓ ^ k * t, Nat.pos_of_ne_zero (mul_ne_zero (pow_pos hℓ.pos k).ne' ht0), hy⟩)
  have hdvd : orderOf y ∣ ℓ ^ k * t := orderOf_dvd_of_pow_eq_one hy
  -- order of y ^ t
  have h1 : orderOf (y ^ t) = orderOf y / Nat.gcd (orderOf y) t := orderOf_pow' y ht0
  have h2 : orderOf (g ^ c) = ℓ ^ k / Nat.gcd (ℓ ^ k) c := by
    by_cases hc : c = 0
    · subst hc
      simp [Nat.div_self (pow_pos hℓ.pos k)]
    · rw [orderOf_pow' g hc, hg]
  have hcop : ¬ ℓ ∣ Nat.gcd (orderOf y) t := fun hd => ht (hd.trans (Nat.gcd_dvd_right _ _))
  have hg0 : Nat.gcd (orderOf y) t ≠ 0 := (Nat.gcd_pos_of_pos_left _ hpos).ne'
  have hv : (orderOf (y ^ t)).factorization ℓ = (orderOf y).factorization ℓ := by
    rw [h1, Nat.factorization_div (Nat.gcd_dvd_left _ _)]
    simp [Nat.factorization_eq_zero_of_not_dvd hcop]
  have hq : (ℓ ^ k / Nat.gcd (ℓ ^ k) c).factorization ℓ = k - tv ℓ k c := by
    have hd : Nat.gcd (ℓ ^ k) c ∣ ℓ ^ k := Nat.gcd_dvd_left _ _
    rw [Nat.factorization_div hd]
    simp [tv, hℓ.factorization_pow]
  rw [← hv, h, h2, hq]

/-- Core of `eq:t` for a finite family: the maximum of `v_ℓ (orderOf (y j))` is `k - s`, where
`s` is the minimum of the truncated valuations `min (k, v_ℓ (c j))`. -/
theorem sup_val_order {ℓ k t : ℕ} {ι : Type*} (J : Finset ι) (hJ : J.Nonempty) {y g : ι → G}
    {c : ι → ℕ} (hℓ : ℓ.Prime) (ht : ¬ ℓ ∣ t) (hy : ∀ j ∈ J, y j ^ (ℓ ^ k * t) = 1)
    (hg : ∀ j ∈ J, orderOf (g j) = ℓ ^ k) (h : ∀ j ∈ J, y j ^ t = g j ^ c j) :
    J.sup (fun j => (orderOf (y j)).factorization ℓ) = k - J.inf' hJ (fun j => tv ℓ k (c j)) := by
  have e : ∀ j ∈ J, (orderOf (y j)).factorization ℓ = k - tv ℓ k (c j) :=
    fun j hj => val_order hℓ ht (hy j hj) (hg j hj) (h j hj)
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    rw [e j hj]
    exact Nat.sub_le_sub_left (Finset.inf'_le (fun j => tv ℓ k (c j)) hj) k
  · obtain ⟨j, hj, hm⟩ := Finset.exists_mem_eq_inf' hJ (fun j => tv ℓ k (c j))
    rw [hm, ← e j hj]
    exact Finset.le_sup (f := fun j => (orderOf (y j)).factorization ℓ) hj

end DucciIIIRead
