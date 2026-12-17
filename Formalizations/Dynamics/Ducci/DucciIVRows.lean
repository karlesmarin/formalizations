/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.Linarith

/-!
# Ducci IV: from separating rows to one integral form with exact orders

The step behind the sufficiency of the theorem on odd profiles: out of one separating row per
length, with the divisibility of the chosen orders, a single integral form has the prescribed order
on every subgroup of the family at once (`rows`), and the same holds after transferring the
construction along a map of families (`transfer`).

The ambient multiplicative lattice is written additively. Apply separately to
`D.filter (fun d => q ∣ d)`, `i d = q ^ v_q(I_d)`, `M = q ^ k`. The restriction is essential for
the constant functional at 3.

## Main results

* `DucciIVRows.rows`: one form with the exact order `i c` on every `S c`
* `DucciIVRows.transfer`: the same across a family of families

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full
  length*, preprint (2026), no DOI yet; theorem on odd profiles, the construction of the proof.
-/

@[expose] public section

namespace DucciIVRows

variable {G : Type*} [AddCommGroup G]

/-- The order on a subgroup is specified by its entire annihilator in ℤ. -/
def Exact (M : ℤ) (f : G →+ ℤ) (S : AddSubgroup G) (a : ℤ) : Prop :=
  ∀ m : ℤ, (∀ x ∈ S, M ∣ m * f x) ↔ a ∣ m

theorem rows (D : Finset ℕ) (S : ℕ → AddSubgroup G) (M : ℤ)
    (i : ℕ → ℤ) (row : ℕ → G →+ ℤ)
    (pos : ∀ d ∈ D, 0 < d)
    (inc : ∀ d ∈ D, ∀ c ∈ D, d ∣ c → S d ≤ S c)
    (compat : ∀ d ∈ D, ∀ c ∈ D, d ∣ c → i d ∣ i c)
    (scale : ∀ d ∈ D, ∃ s : ℤ, s ≠ 0 ∧ M = s * i d)
    (sep : ∀ d ∈ D, ∀ c ∈ D, ¬ d ∣ c → ∀ x ∈ S c, row d x = 0)
    (unitVal : ∀ d ∈ D, ∃ x ∈ S d, IsCoprime (i d) (row d x)) :
    ∃ f : G →+ ℤ, ∀ c ∈ D, Exact M f (S c) (i c) := by
  classical
  choose s hs hM using scale
  let w : ℕ → ℤ := fun d => if h : d ∈ D then s d h else 0
  let F : G → ℤ := fun x => ∑ d ∈ D, w d * row d x
  let f : G →+ ℤ :=
    { toFun := F
      map_zero' := by simp [F]
      map_add' := by intro x y; simp [F, mul_add, Finset.sum_add_distrib] }
  have eqM (d : ℕ) (hd : d ∈ D) : M = w d * i d := by
    simpa [w, hd] using hM d hd
  have kill (d : ℕ) (hd : d ∈ D) (m : ℤ) (hm : i d ∣ m) (x : G) :
      M ∣ m * (w d * row d x) := by
    obtain ⟨r, rfl⟩ := hm
    exact ⟨r * row d x, by rw [eqM d hd]; ring⟩
  refine ⟨f, ?_⟩
  intro c hc m
  constructor
  · intro hm
    by_contra bad
    let B := D.filter (fun d => d ∣ c ∧ ¬ i d ∣ m)
    have hB : B.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hc, dvd_rfl, bad⟩⟩
    let d := B.min' hB
    obtain ⟨hd, hdc, hbad⟩ := Finset.mem_filter.mp (show d ∈ B from B.min'_mem hB)
    obtain ⟨x, hx, hu⟩ := unitVal d hd
    have hsum := hm x (inc d hd c hc hdc hx)
    change M ∣ m * (∑ e ∈ D, w e * row e x) at hsum
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hd] at hsum
    have rest : M ∣ ∑ e ∈ D.erase d, m * (w e * row e x) := by
      apply Finset.dvd_sum
      intro e he
      obtain ⟨hne, heD⟩ := Finset.mem_erase.mp he
      by_cases hed : e ∣ d
      · apply kill e heD
        by_contra h
        have leb : d ≤ e := B.min'_le e (Finset.mem_filter.mpr
          ⟨heD, hed.trans hdc, h⟩)
        exact hne (le_antisymm (Nat.le_of_dvd (pos d hd) hed) leb)
      · simp [sep e heD d hd hed x hx]
    have main : M ∣ m * (w d * row d x) := by
      simpa using dvd_sub hsum rest
    have hw : w d ≠ 0 := by simpa [w, hd] using hs d hd
    obtain ⟨r, hr⟩ := main
    have hdiv : i d ∣ m * row d x := by
      refine ⟨r, mul_left_cancel₀ hw ?_⟩
      calc
        w d * (m * row d x) = m * (w d * row d x) := by ring
        _ = M * r := hr
        _ = w d * (i d * r) := by rw [eqM d hd]; ring
    obtain ⟨a, b, hab⟩ := hu
    obtain ⟨z, hz⟩ := hdiv
    apply hbad
    refine ⟨a * m + b * z, ?_⟩
    calc
      m = (a * i d + b * row d x) * m := by rw [hab, one_mul]
      _ = i d * (a * m) + b * (m * row d x) := by ring
      _ = i d * (a * m + b * z) := by rw [hz]; ring
  · intro hm x hx
    change M ∣ m * (∑ e ∈ D, w e * row e x)
    rw [Finset.mul_sum]
    apply Finset.dvd_sum
    intro e he
    by_cases h : e ∣ c
    · exact kill e he m ((compat e he c hc h).trans hm) x
    · simp [sep e he c hc h x hx]

/-- Input independent of the requested profile. The arithmetic premise reads
    the actual primary orders of every row, not just of compatible profiles.
    In the intended application W p q c is the q-part of the residual order.
    Use i q c = q ^ v_q(I_c), D q = {c in the family | q divides c}. -/
theorem transfer {Q : Type*} (N : ℕ) (D : Q → Finset ℕ)
    (S : ℕ → AddSubgroup G) (M : Q → ℤ)
    (i : Q → ℕ → ℕ) (row : Q → ℕ → G →+ ℤ) (W : ℕ → Q → ℕ → ℕ)
    (pos : ∀ q, ∀ d ∈ D q, 0 < d)
    (inc : ∀ q, ∀ d ∈ D q, ∀ c ∈ D q, d ∣ c → S d ≤ S c)
    (compat : ∀ q, ∀ d ∈ D q, ∀ c ∈ D q, d ∣ c → i q d ∣ i q c)
    (scale : ∀ q, ∀ d ∈ D q, ∃ s : ℤ, s ≠ 0 ∧ M q = s * (i q d : ℤ))
    (sep : ∀ q, ∀ d ∈ D q, ∀ c ∈ D q, ¬ d ∣ c → ∀ x ∈ S c, row q d x = 0)
    (unitVal : ∀ q, ∀ d ∈ D q, ∃ x ∈ S d, IsCoprime (i q d : ℤ) (row q d x))
    (real : ∀ f : Q → G →+ ℤ, ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD N] ∧
      ∀ q, ∀ c ∈ D q, Exact (M q) (f q) (S c) (W p q c : ℤ)) :
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD N] ∧ ∀ q, ∀ c ∈ D q, W p q c = i q c := by
  classical
  have aux (q : Q) := rows (D q) S (M q) (fun d => (i q d : ℤ)) (row q)
    (pos q) (inc q) (fun d hd c hc h => by exact_mod_cast compat q d hd c hc h)
    (scale q) (sep q) (unitVal q)
  choose f hf using aux
  obtain ⟨p, hp, hn, hw⟩ := real f
  refine ⟨p, hp, hn, ?_⟩
  intro q c hc
  have iffDvd (m : ℤ) : (W p q c : ℤ) ∣ m ↔ (i q c : ℤ) ∣ m :=
    (hw q c hc m).symm.trans (hf q c hc m)
  apply Nat.dvd_antisymm
  · exact_mod_cast (iffDvd (i q c)).mpr dvd_rfl
  · exact_mod_cast (iffDvd (W p q c)).mp dvd_rfl

end DucciIVRows
