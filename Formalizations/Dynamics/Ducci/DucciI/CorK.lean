/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Basic

/-!
# Ducci I: the cyclic part for moduli coprime to the length

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper. For a
modulus coprime to an even length `n`, the cyclic part is the kernel of the alternating sum, `D`
maps onto it bijectively, and it has `m^(n-1)` elements (tuple version).

## Main results

* `DucciI.cor_K_coprime`: `K` is the kernel of the alternating sum, `D(ℤ_m^n) = K`, `D` bijective on `K`, `|K| = m^(n-1)`
* `DucciI.cor_K`: the same for `ℤ_{p^l}^n`, `n` even, `p ∤ n`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

/-- If `f` is bijective on a finite `S`, every point of `S` is periodic. -/
theorem periodic_of_bijOn {X : Type*} [Finite X] {f : X → X} {S : Set X}
    (h : Set.BijOn f S S) {x : X} (hx : x ∈ S) : ∃ k, 0 < k ∧ (f^[k]) x = x := by
  let g : S → S := fun y => ⟨f y.1, h.mapsTo y.2⟩
  have hgi : Function.Injective g := by
    intro a b hab
    exact Subtype.ext (h.injOn a.2 b.2 (congrArg Subtype.val hab))
  obtain ⟨j, hj, hjw⟩ := periodic_of_injective hgi ⟨x, hx⟩
  have hcoe : ∀ (j : ℕ) (y : S), ((g^[j]) y : X) = (f^[j]) y.1 := by
    intro j
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
  refine ⟨j, hj, ?_⟩
  have := congrArg Subtype.val hjw
  rw [hcoe] at this
  exact this

/-- For a modulus `m` coprime to the even length `n`: `K` is the kernel of the alternating sum, `D(ℤ_m^n) = K`, `D` is bijective on `K`, and `|K| = m^(n-1)`. -/
theorem cor_K_coprime {n m : ℕ} [NeZero m] (hn : Even n) (hn0 : 0 < n)
    (hcop : Nat.Coprime n m) :
    (cycleSubgroup m n : Set (Fin n → ZMod m))
        = {v | altSum v = 0} ∧
    Set.range (map : (Fin n → ZMod m) → (Fin n → ZMod m)) =
      (cycleSubgroup m n : Set (Fin n → ZMod m)) ∧
    Set.BijOn (map : (Fin n → ZMod m) → (Fin n → ZMod m))
      (cycleSubgroup m n : Set (Fin n → ZMod m))
      (cycleSubgroup m n : Set (Fin n → ZMod m)) ∧
    Nat.card (cycleSubgroup m n) = m ^ (n - 1) := by
  set ker : Set (Fin n → ZMod m) := {v | altSum v = 0} with hker
  have hrange_sub : Set.range (map : (Fin n → ZMod m) → (Fin n → ZMod m)) ⊆ ker :=
    by rintro _ ⟨w, rfl⟩; exact altSum_map_eq_zero hn w
  have hmaps : Set.MapsTo (map : (Fin n → ZMod m) → (Fin n → ZMod m)) ker ker :=
    fun x _ => hrange_sub ⟨x, rfl⟩
  have hinj : Set.InjOn (map : (Fin n → ZMod m) → (Fin n → ZMod m)) ker := by
    intro x hx y hy hxy
    have h1 : map (x - y) = 0 := by
      rw [Papers.arxiv_2502_03345.map_sub, hxy, sub_self]
    have h2 : altSum (x - y) = 0 := by rw [altSum_sub, hx, hy, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_map_eq_zero_of_altSum_eq_zero hn hcop h1 h2)
  have hbij : Set.BijOn (map : (Fin n → ZMod m) → (Fin n → ZMod m)) ker ker :=
    ((Set.toFinite ker).injOn_iff_bijOn_of_mapsTo hmaps).mp hinj
  have hker_sub : ker ⊆ Set.range (map : (Fin n → ZMod m) → (Fin n → ZMod m)) := by
    intro x hx
    obtain ⟨y, _, hy⟩ := hbij.surjOn hx
    exact ⟨y, hy⟩
  have hrange : Set.range (map : (Fin n → ZMod m) → (Fin n → ZMod m)) = ker :=
    Set.Subset.antisymm hrange_sub hker_sub
  -- K = ker
  have hK : (cycleSubgroup m n :
      Set (Fin n → ZMod m)) = ker := by
    apply Set.Subset.antisymm
    · intro v hv
      have hfix : (map^[maxPer m n]) v = v :=
        (mem_cycleSubgroup_iff_iterate_maxPer_eq v).mp hv
      rw [← hrange]
      refine ⟨(map^[maxPer m n - 1]) v, ?_⟩
      have hpos := maxPer_pos m n
      rw [← Function.iterate_succ_apply' map, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      exact hfix
    · intro v hv
      obtain ⟨k, hk, hkv⟩ := periodic_of_bijOn hbij hv
      exact mem_cycleSubgroup_of_iterate_eq hk hkv
  refine ⟨hK, hrange.trans hK.symm, ?_, ?_⟩
  · rw [hK]; exact hbij
  · -- cardinality
    have hsurj : Function.Surjective (altSumHom m n) := by
      intro c
      refine ⟨Pi.single ⟨0, hn0⟩ c, ?_⟩
      rw [altSumHom_apply, altSum_apply, Finset.sum_eq_single (⟨0, hn0⟩ : Fin n)]
      · simp
      · intro b _ hb
        have : b ≠ ⟨0, hn0⟩ := hb
        simp [Pi.single_eq_of_ne this]
      · simp
    have hkerK : (cycleSubgroup m n) =
        (altSumHom m n).ker := by
      apply SetLike.coe_injective
      rw [hK]
      ext v
      simp [hker]
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (altSumHom m n).ker
    have h2 : Nat.card (((Fin n → ZMod m)) ⧸ (altSumHom m n).ker) = m := by
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv]
      simp [Nat.card_eq_fintype_card]
    have h3 : Nat.card (Fin n → ZMod m) = m ^ n := by
      simp [Nat.card_eq_fintype_card]
    rw [h2, h3] at h1
    rw [hkerK]
    have hpl : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have h4 : m ^ n = m * m ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h4] at h1
    have h5 := Nat.eq_of_mul_eq_mul_left hpl h1
    exact h5.symm

/-- For `n` even and `p ∤ n`, `K(ℤ_{p^l}^n)` is the kernel of the alternating sum, `D(ℤ_{p^l}^n) = K`, `D` acts bijectively on `K` and `|K| = p^(l(n-1))`. -/
theorem cor_K {n p l : ℕ} (hn : Even n) (hp : p.Prime) (hpn : ¬ p ∣ n) (_hl : 1 ≤ l) :
    (@cycleSubgroup (p ^ l) n ⟨pow_ne_zero l hp.ne_zero⟩ : Set (Fin n → ZMod (p ^ l)))
        = {v | altSum v = 0} ∧
    Set.range (map : (Fin n → ZMod (p ^ l)) → (Fin n → ZMod (p ^ l))) =
      (@cycleSubgroup (p ^ l) n ⟨pow_ne_zero l hp.ne_zero⟩ : Set (Fin n → ZMod (p ^ l))) ∧
    Set.BijOn (map : (Fin n → ZMod (p ^ l)) → (Fin n → ZMod (p ^ l)))
      (@cycleSubgroup (p ^ l) n ⟨pow_ne_zero l hp.ne_zero⟩ : Set (Fin n → ZMod (p ^ l)))
      (@cycleSubgroup (p ^ l) n ⟨pow_ne_zero l hp.ne_zero⟩ : Set (Fin n → ZMod (p ^ l))) ∧
    Nat.card (@cycleSubgroup (p ^ l) n ⟨pow_ne_zero l hp.ne_zero⟩) = p ^ (l * (n - 1)) := by
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (dvd_zero p) hpn
    · exact h
  have hcop : Nat.Coprime n (p ^ l) :=
    Nat.Coprime.pow_right l ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn).symm
  obtain ⟨h1, h2, h3, h4⟩ := cor_K_coprime hn hn0 hcop
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4, ← pow_mul]

end DucciI
