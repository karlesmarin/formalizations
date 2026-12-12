module
public import Formalizations.Dynamics.Ducci.DucciSixStable
public import Formalizations.Dynamics.Ducci.DucciReturn
public import Mathlib.Tactic.FinCases

/-!
# Periodic witness tuples for the length-six conditions


## Results and constructions

* `DucciSixWitness.stable`
* `DucciSixWitness.anti`
* `DucciSixWitness.stable_two`
* `DucciSixWitness.stable_three`
* `DucciSixWitness.A_mem`
* `DucciSixWitness.B_mem`
-/

@[expose] public section
noncomputable section
namespace DucciSixWitness
open Papers.arxiv_2502_03345 DucciFitting

variable {m : ℕ} [NeZero m]

def S (x : X m 6) := x + shift^[2] x + shift^[4] x

theorem stable (P : X m 6 → Prop)
    (step : ∀ x, P x → P (map x)) (inj : ∀ x y, P x → P y → map x = map y → x = y)
    (x : X m 6) (hx : P x) : x ∈ cycleSubgroup m 6 := by
  have hp (t : ℕ) : P (map^[t] x) := by
    induction t with
    | zero => exact hx
    | succ t ih => rw [Function.iterate_succ_apply']; exact step _ ih
  have h (t : ℕ) : map^[t + maxPer m 6] x = map^[t] x → map^[maxPer m 6] x = x := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply' map t]
      exact fun he => ih (inj _ _ (hp _) (hp _) he)
  exact (mem_cycleSubgroup_iff_iterate_maxPer_eq x).mpr
    (h _ (map_iterate_maxLen_add_maxPer x))

omit [NeZero m] in
theorem anti (x : X m 6) (h : map x = 0) : shift x = -x := by
  rw [map_eq_add_shift] at h
  exact eq_neg_of_add_eq_zero_right h

theorem stable_two (hm : Nat.Coprime 3 m) (x : X m 6) (hx : S x = 0) :
    x ∈ cycleSubgroup m 6 := by
  refine stable (fun z => S z = 0) ?_ ?_ x hx
  · intro y hy
    have eq : S (map y) = map (S y) := by
      unfold S
      rw [Papers.arxiv_2502_03345.map_add, Papers.arxiv_2502_03345.map_add,
        (Function.Commute.iterate_right (map_shift (n := 6) (R := ZMod m)) 2) _,
        (Function.Commute.iterate_right (map_shift (n := 6) (R := ZMod m)) 4) _]
    rw [eq, hy, Papers.arxiv_2502_03345.map_zero]
  · intro y z hy hz h
    let u := y-z
    have hu : map u = 0 := by rw [show u = y-z from rfl, Papers.arxiv_2502_03345.map_sub, h, sub_self]
    have hs : S u = 0 := by
      have eq : S u = S y - S z := by
        unfold S u
        rw [← shiftZPow_ofNat 2 (y-z), ← shiftZPow_ofNat 4 (y-z),
          shiftZPow_sub_vec, shiftZPow_sub_vec]
        simp only [shiftZPow_ofNat]
        abel
      rw [eq, hy, hz, sub_self]
    have h2 : shift^[2] u = u := by
      change shift (shift u) = u
      rw [anti _ hu, shift_neg, anti _ hu, neg_neg]
    rw [S, show shift^[4] u = u by
      rw [show (4:ℕ) = 2+2 by rfl, Function.iterate_add_apply, h2, h2], h2] at hs
    apply sub_eq_zero.mp
    change u = 0
    funext i
    have hun := (ZMod.isUnit_iff_coprime 3 m).mpr hm
    apply hun.mul_left_cancel
    rw [Pi.zero_apply, mul_zero, Nat.cast_ofNat, show (3:ZMod m) = 1+1+1 by norm_num,
      add_mul, add_mul, one_mul]
    exact congrFun hs i

theorem stable_three (hm : Nat.Coprime 2 m) (x : X m 6) (hx : shift^[3] x = x) :
    x ∈ cycleSubgroup m 6 := by
  refine stable (fun z => shift^[3] z = z) ?_ ?_ x hx
  · intro y hy
    rw [← (Function.Commute.iterate_right (map_shift (n := 6) (R := ZMod m)) 3) _, hy]
  · intro y z hy hz h
    let u := y-z
    have hu : map u = 0 := by rw [show u = y-z from rfl, Papers.arxiv_2502_03345.map_sub, h, sub_self]
    have hs : shift^[3] u = u := by
      unfold u
      rw [← shiftZPow_ofNat 3 (y-z), shiftZPow_sub_vec, shiftZPow_ofNat, shiftZPow_ofNat, hy, hz]
    change shift (shift (shift u)) = u at hs
    rw [anti _ hu, shift_neg, anti _ hu, neg_neg, anti _ hu] at hs
    apply sub_eq_zero.mp
    change u = 0
    funext i
    apply ((ZMod.isUnit_iff_coprime 2 m).mpr hm).mul_left_cancel
    rw [Pi.zero_apply, mul_zero, Nat.cast_ofNat, two_mul]
    exact congrFun (show u + u = 0 by nth_rw 1 [← hs]; rw [neg_add_cancel]) i

def A (m : ℕ) : X m 6 := ![1, 0, -1, 0, 0, 0]
def B (m : ℕ) : X m 6 := ![1, 0, 0, 1, 0, 0]

theorem A_mem (hm : Nat.Coprime 3 m) : A m ∈ cycleSubgroup m 6 := by
  apply stable_two hm
  funext i
  fin_cases i
  · change (1:ZMod m) + -1 + 0 = 0; simp
  · change (0:ZMod m) + 0 + 0 = 0; simp
  · change (-1:ZMod m) + 0 + 1 = 0; simp
  · change (0:ZMod m) + 0 + 0 = 0; simp
  · change (0:ZMod m) + 1 + -1 = 0; simp
  · change (0:ZMod m) + 0 + 0 = 0; simp

theorem B_mem (hm : Nat.Coprime 2 m) : B m ∈ cycleSubgroup m 6 := by
  apply stable_three hm
  funext i
  fin_cases i <;> rfl

end DucciSixWitness
