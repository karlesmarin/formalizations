module
public import Formalizations.Dynamics.Ducci.DucciReversal
public import Formalizations.Dynamics.Ducci.DucciAnnihilator
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# Full shift order for prime moduli coprime to lengths of at least three


## Results and constructions

* `DucciPrimeOrder.image_mem`
* `DucciPrimeOrder.full_coprime`
* `DucciPrimeOrder.full`
-/

@[expose] public section
namespace DucciPrimeOrder
open Papers.arxiv_2502_03345 DucciFitting DucciReversal DucciAnnihilator

variable {p n : ℕ} [Fact p.Prime]
theorem image_mem (hn : 0 < n) (hp : Nat.Coprime p n) (x : X p n) :
    map x ∈ cycleSubgroup p n := by
  have hprime := (Fact.out : p.Prime)
  have ht : 1 < p ^ n.totient := Nat.one_lt_pow (Nat.totient_pos.mpr hn).ne' hprime.one_lt
  have hz : (p : Module.End (ZMod p) (X p n)) = 0 := by
    apply LinearMap.ext
    intro y
    funext i
    change (p • y : X p n) i = 0
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h := (Commute.one_left (S p n)).add_pow_prime_pow_eq' hprime n.totient
  rw [hz, zero_mul, add_zero, one_pow] at h
  have he := LinearMap.congr_fun h x
  rw [pow_eval, LinearMap.add_apply, pow_eval] at he
  change map^[p ^ n.totient] x = x + shift^[p ^ n.totient] x at he
  have hs : Function.IsPeriodicPt shift n x := shift_iterate_self x
  rw [← hs.iterate_mod_apply, show p ^ n.totient % n = 1 % n from Nat.ModEq.pow_totient hp,
    hs.iterate_mod_apply] at he
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  refine ⟨p ^ n.totient - 1, by omega, ?_⟩
  rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel ht.le]
  exact he

theorem full_coprime (hn : 3 ≤ n) (hp : Nat.Coprime p n) : orderOf (H p n) = n := by
  refine (orderOf_eq_iff (by omega : 0 < n)).mpr ⟨?_, ?_⟩
  · ext x : 1
    exact Subtype.ext ((H_pow x n).trans (shift_iterate_self x.val))
  intro t ht ht0 he
  let u : X p n := fun i => if i.val = 1 then 1 else 0
  have hu (i : Fin n) : map u i = if i.val ≤ 1 then 1 else 0 := by
    rw [map_apply_eq_add_shift, shift_apply_mk]
    dsimp only [u]
    have hh : (i.val + 1) % n = 1 ↔ i.val = 0 := by
      by_cases h : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [show i.val + 1 = n by omega, Nat.mod_self]; omega
    split_ifs <;> first | omega | simp
  let x : cycleSubgroup p n := ⟨map u, image_mem (by omega) hp u⟩
  have fix : shift^[t] (map u) = map u := by
    change shift^[t] x.val = x.val
    rw [← H_pow, he]
    rfl
  have check (i : ℕ) (hi : i ≤ 1) : (i + t) % n ≤ 1 := by
    have h := congrFun fix ⟨i, by omega⟩
    rw [shift_iterate_apply_mk, hu, hu, ite_eq_left hi] at h
    by_contra hn'
    rw [ite_eq_right hn'] at h
    exact zero_ne_one h
  have h0 := check 0 (by decide)
  rw [zero_add, Nat.mod_eq_of_lt ht] at h0
  have h1 := check 1 (by decide)
  rw [Nat.mod_eq_of_lt (by omega : 1 + t < n)] at h1
  omega

theorem full (hn : 3 ≤ n) (hp : ¬ p ∣ 2 * n) : orderOf (H p n) = n :=
  full_coprime hn ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h => hp (h.trans (Nat.dvd_mul_left n 2))))

end DucciPrimeOrder
