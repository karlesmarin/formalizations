module
public import Formalizations.Dynamics.Ducci.DucciFullOrder
public import Formalizations.Dynamics.Ducci.DucciShiftCriteria

/-!
# A common phase criterion for divisors of the number of shifts


## Results and constructions

* `DucciPhase.phase`
-/

@[expose] public section
namespace DucciPhase
open DucciReversal DucciReturn DucciRadical DucciStride

theorem phase {m n d : ℕ} [NeZero m] [NeZero n]
    (ho : orderOf (H m n) = n) (hd : d ∣ orderOf (D m n)) (hn : d ∣ n) :
    d ∣ (B m n).ncard ↔ ∃ j : ℕ, Nat.Coprime j d ∧
      Rel m n (orderOf (D m n) / d) ((n / d) * j) := by
  let x := D m n
  let y := H m n
  have hp (z) : z ∈ Subgroup.zpowers y ↔ ∃ j : ℕ, y ^ j = z :=
    mem_powers_iff_mem_zpowers.symm.trans (Submonoid.mem_powers_iff z y)
  obtain ⟨r, hr, hdiv⟩ := DucciFirstReturn.subgroup_first_return x (Subgroup.zpowers y)
  obtain ⟨b, hb⟩ := (hp _).mp ((hdiv r).mpr dvd_rfl)
  have hf : First m n r b := by
    simp only [First, rel_iff]
    exact ⟨hb.symm, hr, fun t j ht he =>
      Nat.le_of_dvd ht ((hdiv t).mp ((hp _).mpr ⟨j, he.symm⟩))⟩
  have hrp : r ∣ orderOf x := (hdiv _).mp (by rw [pow_orderOf_eq_one]; exact one_mem _)
  have hc : (B m n).ncard = orderOf x / r := calc
    _ = n / Nat.gcd n b := DucciFullOrder.card hf ho
    _ = orderOf (y ^ b) := by rw [orderOf_pow, show orderOf y = n from ho]
    _ = _ := by rw [hb, orderOf_pow_of_dvd hr.ne' hrp]
  have aux : d ∣ (B m n).ncard ↔ x ^ (orderOf x / d) ∈ Subgroup.zpowers y := by
    rw [hc, hdiv, Nat.dvd_div_iff_mul_dvd hrp, Nat.dvd_div_iff_mul_dvd hd, Nat.mul_comm r d]
  rw [aux]
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := (hp _).mp hx
    have hdn : d ∣ orderOf y := ho.symm ▸ hn
    have hdj : orderOf y / d ∣ j := by
      rw [Nat.div_dvd_iff_dvd_mul hdn (Nat.pos_of_dvd_of_pos hn (NeZero.pos n)),
        orderOf_dvd_iff_pow_eq_one, Nat.mul_comm d j, pow_mul, hj, ← pow_mul,
        Nat.div_mul_cancel hd, pow_orderOf_eq_one]
    obtain ⟨k, hk⟩ := hdj
    have hm : x ^ (orderOf x / d) ∈ Submonoid.powers (y ^ (orderOf y / d)) :=
      ⟨k, by change (y ^ (orderOf y / d)) ^ k = _; rw [← pow_mul, ← hk, hj]⟩
    obtain ⟨i, hi, he⟩ := (DucciShiftCriteria.normalizedCommonPhase x y d hd hdn).mp hm
    rw [show orderOf y = n from ho, ← pow_mul] at he
    exact ⟨i, hi, (rel_iff _ _ _ _).mpr he.symm⟩
  · rintro ⟨j, _, h⟩
    exact (hp _).mpr ⟨_, ((rel_iff _ _ _ _).mp h).symm⟩
end DucciPhase
