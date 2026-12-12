module
public import Formalizations.Dynamics.Ducci.DucciSixWitness

/-!
# Parity of return times and shift classes at length six


## Results and constructions

* `DucciSixParity.parity`
-/

@[expose] public section
namespace DucciSixParity
open Papers.arxiv_2502_03345 DucciFitting DucciReversal DucciSixWitness

theorem parity {m a b : ℕ} [NeZero m] (hm : 1 < m) (hr : DucciStride.Rel m 6 a b) :
    ∃ e δ : ℕ, a = 2 * e ∧ b ≡ e + 3 * δ [MOD 6] := by
  have : Fact (1 < m) := ⟨hm⟩
  let V : X m 6 := ![1, 0, -1, 1, 0, -1]
  have hs : shift^[3] V = V := by funext i; fin_cases i <;> rfl
  have hd : map^[3] V = -V := by
    funext i
    fin_cases i <;> norm_num [Function.iterate_succ_apply, V, Fin.add_def]
  have hd6 : Function.IsPeriodicPt map 6 V := by
    change map^[3 + 3] V = V
    rw [Function.iterate_add_apply, hd, map_iterate_neg, hd, neg_neg]
  have hv : V ∈ cycleSubgroup m 6 := by
    rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
    exact ⟨6, by decide, hd6⟩
  have he := (DucciReturn.rel_iff m 6 a b).mp hr
  have hc := pow_eq_pow_iff_modEq.mp (constraint a b he)
  have ho : orderOf (H m 6) ∣ 6 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    ext x : 1
    exact Subtype.ext ((H_pow x 6).trans (shift_iterate_self x.val))
  have fix (t : ℕ) (ht : orderOf (H m 6) ∣ t) (u : cycleSubgroup m 6) :
      shift^[t] u.val = u.val := by rw [← H_pow, orderOf_dvd_iff_pow_eq_one.mp ht]; rfl
  have h3 : 3 ∣ orderOf (H m 6) := by
    by_contra hn
    have hh := ((Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm).dvd_of_dvd_mul_left
      (show orderOf (H m 6) ∣ 3 * 2 from ho)
    exact one_ne_zero (show (1 : ZMod m) = 0 from congrFun (fix 2 hh ⟨V, hv⟩) 1)
  have h2 : a % 2 = 0 := by
    by_contra hn
    have he3 : D m 6 ^ (3 * a) = H m 6 ^ (3 * b) := by
      rw [Nat.mul_comm 3 a, Nat.mul_comm 3 b, pow_mul, pow_mul, he]
    have hV : map^[3 * a] V = V := by
      let v : cycleSubgroup m 6 := ⟨V, hv⟩
      change map^[3 * a] v.val = v.val
      rw [← D_pow, he3, H_pow, Function.iterate_mul]
      exact Function.IsFixedPt.iterate (show Function.IsFixedPt (shift^[3]) V from hs) b
    rw [← hd6.iterate_mod_apply, show 3 * a % 6 = 3 by omega, hd] at hV
    have hm2 : m = 2 := by
      have hh := ZMod.neg_one_eq_one_iff.mp (show (-1 : ZMod m) = 1 from congrFun hV 0)
      omega
    have hh : 2 ∣ orderOf (H m 6) := by
      by_contra hno
      have hht := ((Nat.prime_two.coprime_iff_not_dvd.mpr hno).symm).dvd_of_dvd_mul_left
        (show orderOf (H m 6) ∣ 2 * 3 from ho)
      have hA := A_mem (m := m) (by rw [hm2]; decide)
      exact zero_ne_one (show (0 : ZMod m) = 1 from congrFun (fix 3 hht ⟨_, hA⟩) 0)
    have hmod : 2 * b % 2 = a % 2 := hc.of_dvd hh
    omega
  have hmod : 2 * b % 3 = a % 3 := hc.of_dvd h3
  have hf : b % 6 = (a / 2 + 3 * 0) % 6 ∨ b % 6 = (a / 2 + 3 * 1) % 6 := by omega
  exact hf.elim (fun h => ⟨a / 2, 0, by omega, h⟩) (fun h => ⟨a / 2, 1, by omega, h⟩)

end DucciSixParity
