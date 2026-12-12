module
public import Formalizations.Dynamics.Ducci.DucciAnnihilator
public import Formalizations.Dynamics.Ducci.DucciWPowers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# The periodic factors at length six over powers of two and three


## Results and constructions

* `DucciSixStable.even_sum`
* `DucciSixStable.third`
* `DucciSixStable.order_six`
* `DucciSixStable.W_eq`
* `DucciSixStable.two_factor`
* `DucciSixStable.three_factor`
* `DucciSixStable.power_two`
* `DucciSixStable.power_three`
* `DucciSixStable.time_iff`
-/

@[expose] public section
noncomputable section
namespace DucciSixStable
open Papers.arxiv_2502_03345 DucciFitting DucciAnnihilator

theorem even_sum {k : ℕ} (x : cycleSubgroup (2 ^ k) 6) :
    x.val + shift^[2] x.val + shift^[4] x.val = 0 := by
  let y := x.val + shift^[2] x.val + shift^[4] x.val
  have hm (r : ℕ) : shift^[r] x.val ∈ cycleSubgroup (2 ^ k) 6 := by
    rw [← shiftZPow_ofNat]
    exact shiftZPow_mem_cycleSubgroup x.property _
  have hy : y ∈ cycleSubgroup (2 ^ k) 6 := add_mem (add_mem x.property (hm 2)) (hm 4)
  have h2 : shift (shift y) = y := by
    change shift^[2] y = y
    unfold y
    rw [shift_iterate_add, shift_iterate_add, ← Function.iterate_add_apply shift 2 2,
      ← Function.iterate_add_apply shift 2 4, shift_iterate_self, add_comm _ x.val, add_assoc]
  have hd : map (map y) = (2 : ℕ) • map y := by
    have hs : shift (map y) = map y := by
      rw [map_eq_add_shift, shift_add, h2, add_comm]
    rw [map_eq_add_shift (map y), hs, two_smul]
  have hi (r : ℕ) : map^[r] (map y) = (2 ^ r : ℕ) • map y := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply, hd, map_iterate_smul, ih, smul_smul, pow_succ']
  have hz : map^[k + 1] y = 0 := by
    rw [Function.iterate_succ_apply, hi]
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  have h := (mem_cycleSubgroup_iff_mem_cycle_self y).mp hy
  rw [← cycle_map_iterate (k + 1) y, hz, cycle_zero] at h
  exact h

theorem third {k : ℕ} (x : cycleSubgroup (3 ^ k) 6) : shift^[3] x.val = x.val := by
  let y := shift^[3] x.val - x.val
  have hy : y ∈ cycleSubgroup (3 ^ k) 6 := by
    apply sub_mem _ x.property
    rw [← shiftZPow_ofNat]
    exact shiftZPow_mem_cycleSubgroup x.property _
  have hs : shift^[3] y = -y := by
    unfold y
    rw [← shiftZPow_ofNat 3 (shift^[3] x.val - x.val), shiftZPow_sub_vec,
      shiftZPow_ofNat, shiftZPow_ofNat, ← Function.iterate_add_apply,
      shift_iterate_self, neg_sub]
  have hd : map^[3] y = (3 : ℕ) • shift (map y) := by
    change y + shift y + shift (y + shift y) +
      shift (y + shift y + shift (y + shift y)) = (3 : ℕ) • shift (y + shift y)
    change shift (shift (shift y)) = -y at hs
    simp only [shift_add, hs]
    abel
  have hi (r : ℕ) : map^[3*r] y = (3^r : ℕ) • shift^[r] (map^[r] y) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hd, map_iterate_smul, map_iterate_shift,
        ← Function.iterate_succ_apply, Function.iterate_succ_apply' map, ih, Papers.arxiv_2502_03345.map_smul,
        (Function.Commute.iterate_right (map_shift (n := 6) (R := ZMod (3^k))) r) _,
        shift_smul, smul_smul, pow_succ', Function.iterate_succ_apply' shift,
        Function.iterate_succ_apply' map]
  have hz : map^[3*k] y = 0 := by
    rw [hi]
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  have h := (mem_cycleSubgroup_iff_mem_cycle_self y).mp hy
  rw [← cycle_map_iterate (3*k) y, hz, cycle_zero] at h
  exact sub_eq_zero.mp h

theorem order_six {m : ℕ} (x : X m 6) : xbar x ^ 6 = 1 := by
  have h := (relation x 0 6).mp (by rw [Function.iterate_zero_apply, shift_iterate_self])
  exact h.symm.trans (pow_zero _)

def W {m : ℕ} (x : X m 6) := (1 + xbar x)^2 * xbar x^5

theorem W_eq {m : ℕ} (x : X m 6) : W x = 2 + xbar x + xbar x ^ 5 := by
  unfold W
  linear_combination (2 + xbar x) * order_six x

theorem two_factor {k : ℕ} (v : cycleSubgroup (2 ^ k) 6) :
    1 + xbar v.val ^ 2 + xbar v.val ^ 4 = 0 := by
  unfold xbar
  let f := Ideal.Quotient.mk (ann v.val)
  change 1 + f _ ^ 2 + f _ ^ 4 = 0
  rw [← map_one f, ← map_pow, ← map_pow, ← _root_.map_add, ← _root_.map_add,
    ← _root_.map_zero f, quotient_eq, _root_.map_add, _root_.map_add, map_one,
    map_pow, map_pow, action_gen, _root_.map_zero, LinearMap.add_apply,
    LinearMap.add_apply, pow_eval, pow_eval]
  exact even_sum v

theorem three_factor {k : ℕ} (v : cycleSubgroup (3 ^ k) 6) :
    xbar v.val ^ 3 = 1 := by
  have h := (relation v.val 0 3).mp (third v).symm
  exact h.symm.trans (pow_zero _)

theorem power_two {k : ℕ} (v : cycleSubgroup (2 ^ k) 6) (e : ℕ) :
    W v.val ^ e = ((DucciWPowers.twoCoeffs e).1 : R (2^k) 6 ⧸ ann v.val) +
      (DucciWPowers.twoCoeffs e).2 * xbar v.val ^ 3 := by
  have h : W v.val = 2 - xbar v.val ^ 3 := by
    rw [W_eq]
    linear_combination xbar v.val * two_factor v
  rw [h]
  refine DucciWPowers.two_power (xbar v.val ^ 3) ?_ e
  rw [← pow_add]
  exact order_six _

theorem power_three {k : ℕ} (v : cycleSubgroup (3 ^ k) 6) (e : ℕ) :
    W v.val ^ e = 1 + (DucciWPowers.threeCoeff e : R (3^k) 6 ⧸ ann v.val) *
      (1 + xbar v.val + xbar v.val ^ 2) := by
  have h : W v.val = 1 + (1 + xbar v.val + xbar v.val ^ 2) := by
    rw [W_eq]
    linear_combination xbar v.val ^ 2 * three_factor v
  rw [h]
  refine DucciWPowers.three_power (1 + xbar v.val + xbar v.val ^ 2) ?_ e
  linear_combination (xbar v.val + 2) * three_factor v

private theorem time_aux {A : Type*} [CommRing A] (y : A) (hy : y^6 = 1) (e b : ℕ) :
    (1+y)^(2*e) = y^(b+e) ↔ ((1+y)^2 * y^5)^e = y^b := by
  have hw : (1+y)^2 * y^5 * y = (1+y)^2 := by
    rw [mul_assoc, ← pow_succ, hy, mul_one]
  rw [pow_mul, pow_add]
  conv_lhs => lhs; rw [← hw, mul_pow]
  constructor
  · intro h
    have hh := congrArg (fun z => z * (y ^ 5) ^ e) h
    simp only [mul_assoc, ← mul_pow, ← pow_succ', hy, one_pow, mul_one] at hh
    exact hh
  · intro h
    rw [h]

theorem time_iff {m : ℕ} (x : X m 6) (e b : ℕ) :
    map^[2*e] x = shift^[b+e] x ↔ W x ^ e = xbar x ^ b :=
  (relation x _ _).trans (time_aux (xbar x) (order_six x) e b)

end DucciSixStable
