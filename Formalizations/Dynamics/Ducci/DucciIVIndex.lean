/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Formalizations.Dynamics.Ducci.DucciRadical
public import Formalizations.Dynamics.Ducci.DucciIIIProjection

/-!
# Ducci IV: the realised shifts form a subgroup, and the index divides along divisors

The set `B(n,p)` of shifts `j` with `D^t = H^j` on the cyclic part for some `t > 0` is an additive
subgroup of `ℤ/n`: it is the set of multiples of `Iₙ = n / |B(n,p)|`, and `Iₙ ∣ n`. Projecting a
realised shift to a divisor length `b ∣ n` gives `I_b ∣ Iₙ`. No hypothesis on `p` or on `n ≥ 3` is
needed.

## Main results

* `DucciIVIndex.zero_mem`: the zero shift is realised
* `DucciIVIndex.add_mem`: realised shifts are closed under addition
* `DucciIVIndex.I`: the index `Iₙ = n / |B(n,p)|`
* `DucciIVIndex.B_eq_multiples`: `j ∈ B(n,p)` if and only if `Iₙ ∣ j`
* `DucciIVIndex.I_dvd`: `Iₙ ∣ n`
* `DucciIVIndex.I_dvd_of_dvd`: if `b ∣ n` then `I_b ∣ Iₙ`

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; Section 1, paragraph before thm:main.
-/

@[expose] public section

noncomputable section
namespace DucciIVIndex
open Papers.arxiv_2502_03345 DucciFitting DucciStride DucciRadical DucciReversal

variable (p n : ℕ) [NeZero p] [NeZero n]
variable {b : ℕ}

omit [NeZero n] in
/-- The shift `H` has `H ^ n = 1` on the cyclic part. -/
theorem H_pow_length : H p n ^ n = 1 := by
  ext x : 1
  apply Subtype.ext
  rw [H_pow]
  exact shift_iterate_self x.val

/-- The integers `j` with `H ^ j ∈ ⟨D⟩`, an additive subgroup of `ℤ`. -/
def shiftSubgroup : AddSubgroup ℤ where
  carrier := {j | H p n ^ j ∈ Subgroup.zpowers (D p n)}
  zero_mem' := by simp
  add_mem' := by
    intro i j hi hj
    simp only [Set.mem_ofPred_eq] at *
    rw [zpow_add]
    exact Subgroup.mul_mem _ hi hj
  neg_mem' := by
    intro i hi
    simp only [Set.mem_ofPred_eq] at *
    rw [zpow_neg]
    exact Subgroup.inv_mem _ hi

omit [NeZero n] in
/-- A residue `j : Fin n` is a realised shift iff `j ∈ shiftSubgroup`. -/
theorem mem_B_iff (j : Fin n) : j ∈ B p n ↔ (j.val : ℤ) ∈ shiftSubgroup p n := by
  constructor
  · rintro ⟨a, -, h⟩
    rw [DucciReturn.rel_iff] at h
    show H p n ^ (j.val : ℤ) ∈ Subgroup.zpowers (D p n)
    rw [zpow_natCast, ← h]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) a
  · intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (show H p n ^ (j.val : ℤ) ∈ _ from h)
    have hd : 0 < orderOf (D p n) := orderOf_pos _
    have hnn : 0 ≤ k % (orderOf (D p n) : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hd.ne')
    refine ⟨(k % (orderOf (D p n) : ℤ)).toNat + orderOf (D p n), by omega, ?_⟩
    rw [DucciReturn.rel_iff, pow_add, pow_orderOf_eq_one, mul_one, ← zpow_natCast,
      Int.toNat_of_nonneg hnn, zpow_mod_orderOf, hk, zpow_natCast]

/-- The generator of `shiftSubgroup`: a positive divisor `e` of `n` with `j ∈ shiftSubgroup ↔ e ∣ j`. -/
theorem exists_generator :
    ∃ e : ℕ, 0 < e ∧ e ∣ n ∧ ∀ j : ℤ, j ∈ shiftSubgroup p n ↔ (e : ℤ) ∣ j := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := shiftSubgroup p n)
  have mem : ∀ j : ℤ, j ∈ shiftSubgroup p n ↔ ((g : ℤ).natAbs : ℤ) ∣ j := by
    intro j
    rw [Int.natAbs_dvd]
    constructor
    · intro hj
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨j, hj⟩)
      have h2 : k • (g : ℤ) = j := by simpa using congrArg Subtype.val hk
      exact ⟨k, by rw [← h2, smul_eq_mul, mul_comm]⟩
    · rintro ⟨c, rfl⟩
      have := (c • g).property
      simpa [mul_comm] using this
  have hn : (n : ℤ) ∈ shiftSubgroup p n := by
    show H p n ^ (n : ℤ) ∈ Subgroup.zpowers (D p n)
    rw [zpow_natCast, H_pow_length]
    exact Subgroup.one_mem _
  have hdvd : (g : ℤ).natAbs ∣ n := Int.natCast_dvd_natCast.mp ((mem _).mp hn)
  exact ⟨_, Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n)), hdvd, mem⟩

omit [NeZero n] in
/-- Membership in `B p n` is divisibility by the generator `e` of `shiftSubgroup`. -/
theorem mem_B_iff_dvd {e : ℕ} (he : ∀ j : ℤ, j ∈ shiftSubgroup p n ↔ (e : ℤ) ∣ j) (j : Fin n) :
    j ∈ B p n ↔ e ∣ j.val := by
  rw [mem_B_iff, he, Int.natCast_dvd_natCast]

omit [NeZero n] in
/-- `|B p n| = n / e` for the generator `e` of `shiftSubgroup`. -/
theorem ncard_B {e : ℕ} (he0 : 0 < e) (hen : e ∣ n)
    (he : ∀ j : ℤ, j ∈ shiftSubgroup p n ↔ (e : ℤ) ∣ j) : (B p n).ncard = n / e := by
  have hlt : ∀ k : Fin (n / e), k.val * e < n := fun k => by
    have := Nat.mul_lt_mul_of_pos_right k.2 he0
    rwa [Nat.div_mul_cancel hen] at this
  let f : Fin (n / e) → Fin n := fun k => ⟨k.val * e, hlt k⟩
  have hf : Function.Injective f := fun a b h => by
    have h' : a.val * e = b.val * e := congrArg Fin.val h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right he0 h')
  have hB : B p n = Set.range f := by
    ext j
    rw [mem_B_iff_dvd p n he]
    constructor
    · rintro ⟨c, hc⟩
      have hcl : c < n / e := by
        by_contra hcn
        have h1 := Nat.mul_le_mul_right e (not_lt.mp hcn)
        rw [Nat.div_mul_cancel hen] at h1
        have hj := j.2
        rw [hc] at hj
        exact absurd hj (not_lt.mpr (by rw [mul_comm]; exact h1))
      exact ⟨⟨c, hcl⟩, Fin.ext (by simp [f, hc, mul_comm])⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k.val, by simp [f, mul_comm]⟩
  rw [hB, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The index `I_n = n / |B(n,p)|`. -/
def I : ℕ := n / (B p n).ncard

/-- `B p n` is the set of multiples of `I p n` modulo `n`, and `I p n ∣ n`. -/
theorem I_spec : I p n ∣ n ∧ ∀ j : Fin n, j ∈ B p n ↔ I p n ∣ j.val := by
  obtain ⟨e, he0, hen, he⟩ := exists_generator p n
  have hI : I p n = e := by
    unfold I
    rw [ncard_B p n he0 hen he]
    exact Nat.div_div_self hen (NeZero.ne n)
  rw [hI]
  exact ⟨hen, mem_B_iff_dvd p n he⟩

/-- `I p n` divides `n`. -/
theorem I_dvd : I p n ∣ n := (I_spec p n).1

/-- `j ∈ B p n` iff `I p n ∣ j`: `B p n` is the subgroup of multiples of `I p n` in `ℤ/n`. -/
theorem B_eq_multiples (j : Fin n) : j ∈ B p n ↔ I p n ∣ j.val := (I_spec p n).2 j

/-- `0 ∈ B p n`: some positive power of `D` is the identity on the cyclic part. -/
theorem zero_mem : (0 : Fin n) ∈ B p n := by
  rw [B_eq_multiples]
  simp

/-- `B p n` is closed under addition modulo `n`. -/
theorem add_mem {i j : Fin n} (hi : i ∈ B p n) (hj : j ∈ B p n) : i + j ∈ B p n := by
  rw [B_eq_multiples] at *
  rw [Fin.val_add]
  exact (Nat.dvd_mod_iff (I_dvd p n)).mpr (dvd_add hi hj)

/-- `B p n` as an additive subgroup of `Fin n` (`= ℤ/n`). -/
def BSubgroup : AddSubgroup (Fin n) where
  carrier := B p n
  zero_mem' := zero_mem p n
  add_mem' := add_mem p n
  neg_mem' := by
    intro j hj
    rw [B_eq_multiples] at *
    rw [Fin.val_neg']
    exact (Nat.dvd_mod_iff (I_dvd p n)).mpr (Nat.dvd_sub (I_dvd p n) hj)

/-- If `b ∣ n` then `I_b ∣ I_n`. No hypothesis such as `p ∤ 2n` is needed. -/
theorem I_dvd_of_dvd [NeZero b] (hb : b ∣ n) : I p b ∣ I p n := by
  have hn : I p n ∣ n := I_dvd p n
  have hmem : (⟨I p n % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) ∈ B p n := by
    rw [B_eq_multiples]
    exact (Nat.dvd_mod_iff hn).mpr dvd_rfl
  have h1 := (B_eq_multiples p b _).mp (DucciIIIProjection.mem_B_proj hb hmem)
  have h2 : I p n % n % b = I p n % b := Nat.mod_mod_of_dvd _ hb
  simp only [h2] at h1
  have h3 : I p b ∣ b := I_dvd p b
  have h4 := Nat.mod_add_div (I p n) b
  rw [← h4]
  exact dvd_add h1 (dvd_mul_of_dvd_left h3 _)

end DucciIVIndex
