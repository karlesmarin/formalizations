module
public import Formalizations.Dynamics.Ducci.DucciPrimeOrder
public import Formalizations.Dynamics.Ducci.DucciRadical
public import Mathlib.Algebra.CharP.Lemmas

/-!
# An inverse shift from iterated Frobenius on the periodic part


## Results and constructions

* `DucciIIIFrobenius.frobenius`
* `DucciIIIFrobenius.criterion`
* `DucciIIIFrobenius.five`
-/

@[expose] public section
namespace DucciIIIFrobenius
open Papers.arxiv_2502_03345 DucciFitting DucciReversal DucciAnnihilator
  DucciReturn DucciRadical DucciStride

variable {p n : ℕ} [Fact p.Prime]

theorem frobenius (t : ℕ) (x : X p n) : map^[p^t] x = x + shift^[p^t] x := by
  have hz : (p : Module.End (ZMod p) (X p n)) = 0 := by
    apply LinearMap.ext
    intro y
    funext i
    change (p • y : X p n) i = 0
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h := (Commute.one_left (S p n)).add_pow_prime_pow_eq' (Fact.out : p.Prime) t
  rw [hz, zero_mul, add_zero, one_pow] at h
  have he := LinearMap.congr_fun h x
  rw [pow_eval, LinearMap.add_apply, pow_eval] at he
  exact he

theorem criterion {t : ℕ} (hn : 3 ≤ n) (hd : n ∣ p^t + 1) :
    Rel p n (p^t-1) (n-1) ∧ (B p n).ncard = n := by
  have hpos := pow_pos (Fact.out : p.Prime).pos t
  have ht := Nat.le_of_dvd (by omega : 0 < p^t+1) hd
  have ht0 : t ≠ 0 := by intro h; rw [h, pow_zero] at ht; omega
  have hc : Nat.Coprime p n := by
    refine (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h => ?_
    exact (Fact.out : p.Prime).not_dvd_one
      ((Nat.dvd_add_iff_right (dvd_pow_self p ht0)).mpr (h.trans hd))
  have hs : H p n ^ n = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (DucciPrimeOrder.full_coprime hn hc).dvd
  have hi : D p n ^ (p^t-1) * H p n = 1 := by
    apply mul_right_cancel (b := D p n)
    rw [mul_assoc, ← commute.eq, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos, one_mul]
    ext x : 1
    apply Subtype.ext
    rw [Equiv.Perm.mul_apply, D_pow, frobenius]
    change shift x.val + shift^[p^t] (shift x.val) = map x.val
    have hc : shift^[p^t+1] x.val = x.val := by
      obtain ⟨k, hk⟩ := hd
      rw [hk, Function.iterate_mul]
      exact Function.IsFixedPt.iterate (show Function.IsFixedPt (shift^[n]) x.val
        from shift_iterate_self x.val) k
    rw [← Function.iterate_succ_apply, hc, add_comm, map_eq_add_shift]
  constructor
  · apply (rel_iff p n _ _).mpr
    apply mul_right_cancel (b := H p n)
    rw [hi, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), hs]
  · have hb : B p n = Set.univ := by
      apply Set.eq_univ_of_forall
      intro j
      refine ⟨(p^t-1)*(n-j.val), Nat.mul_pos (by omega) (by omega), (rel_iff p n _ _).mpr ?_⟩
      apply mul_right_cancel (b := H p n ^ (n-j.val))
      rw [pow_mul, ← (commute.pow_left (p^t-1)).mul_pow, hi, one_pow,
        ← pow_add, Nat.add_sub_of_le j.isLt.le, hs]
    simp [hb]

theorem five (hp : p ≠ 5) (hr : p % 5 ≠ 1) : (B p 5).ncard = 5 := by
  have h0 : ¬ 5 ∣ p := fun h => hp (((Fact.out : p.Prime).dvd_iff_eq (by decide : 5 ≠ 1)).mp h)
  by_cases h4 : p % 5 = 4
  · exact (criterion (p := p) (t := 1) (by decide : 3 ≤ 5) (by rw [pow_one]; omega)).2
  have h : p % 5 = 2 ∨ p % 5 = 3 := by omega
  apply (criterion (p := p) (t := 2) (by decide : 3 ≤ 5) ?_).2
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  rcases h with h | h <;> rw [h]

end DucciIIIFrobenius
