module
public import Formalizations.Dynamics.Ducci.DucciFullOrder
public import Formalizations.Dynamics.Ducci.DucciPrimeOrder
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

/-!
# Shift counts at length four in terms of the order of two modulo an odd prime


## Results and constructions

* `DucciFour.fixed_pow`
* `DucciFour.enough`
* `DucciFour.necessary`
* `DucciFour.card`
-/

@[expose] public section
namespace DucciFour
open Papers.arxiv_2502_03345 DucciFitting DucciReversal DucciReturn DucciRadical DucciStride
variable {p : ℕ} [Fact p.Prime]

theorem fixed_pow (u : X p 4) (hu : shift u = u) (r : ℕ) :
    map^[r] u = (2 : ZMod p)^r • u := by
  have hd : map u = (2 : ZMod p) • u := by rw [map_eq_add_shift, hu, two_smul]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, hd, map_iterate_smul, ih, smul_smul, pow_succ']

theorem enough (h2 : (2 : ZMod p) ≠ 0) {e δ : ℕ} (hs : (2 : ZMod p)^e = (-1)^δ) :
    Rel p 4 (2*e) (e + 2*δ) := by
  intro x
  let u := x.val + shift^[2] x.val
  let v := x.val - shift^[2] x.val
  have hu : shift u = u := by
    obtain ⟨y, hy⟩ := DucciFitting.bijective.2 x
    unfold u
    rw [← hy]
    change shift (map y.val + shift (shift (map y.val))) = map y.val + shift (shift (map y.val))
    have h4 : shift (shift (shift (shift y.val))) = y.val := shift_iterate_self _
    simp only [map_eq_add_shift, shift_add, h4]
    abel
  have hv : shift (shift v) = -v := by
    have h4 : shift (shift (shift (shift x.val))) = x.val := shift_iterate_self _
    change shift (shift (x.val - shift (shift x.val))) = -(x.val - shift (shift x.val))
    rw [shift_sub, shift_sub, h4, neg_sub]
  have hdu : map^[2*e] u = shift^[e+2*δ] u := by
    rw [fixed_pow u hu, Nat.mul_comm 2 e, pow_mul, hs, pow_right_comm, neg_sq, one_pow, one_pow,
      one_smul]
    exact (Function.IsFixedPt.iterate (show Function.IsFixedPt shift u from hu) _).symm
  have hd : map^[2] v = (2 : ZMod p) • shift v := by
    change map (map v) = _
    simp only [map_eq_add_shift, shift_add, hv, two_smul]
    abel
  have hp (r : ℕ) : map^[2*r] v = (2 : ZMod p)^r • shift^[r] v := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hd, map_iterate_smul,
        map_iterate_shift, ih, shift_smul, smul_smul, pow_succ', Function.iterate_succ_apply']
  have hq (r : ℕ) : shift^[2*r] v = (-1 : ZMod p)^r • v := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, shift_iterate_smul,
        show shift^[2] v = -v from hv, pow_succ, mul_smul, neg_one_smul]
  have hdv : map^[2*e] v = shift^[e+2*δ] v := by
    rw [hp, hs, Function.iterate_add_apply, hq, shift_iterate_smul]
  have he := congrArg₂ (· + ·) hdu hdv
  rw [← map_iterate_add, ← shift_iterate_add,
    show u + v = (2 : ZMod p) • x.val by unfold u v; rw [two_smul]; abel,
    map_iterate_smul, shift_iterate_smul] at he
  funext i
  exact mul_left_cancel₀ h2 (congrFun he i)

theorem necessary (h2 : (2 : ZMod p) ≠ 0) (ho : orderOf (H p 4) = 4)
    {t b : ℕ} (h : Rel p 4 t b) : orderOf (2 : ZMod p) ∣ t ∧ 2 ∣ t := by
  let u : X p 4 := fun _ => 1
  have hu : shift u = u := rfl
  have hm : u ∈ cycleSubgroup p 4 := by
    rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
    refine ⟨orderOf (2 : ZMod p), h2.isUnit.isOfFinOrder.orderOf_pos, ?_⟩
    rw [fixed_pow u hu, pow_orderOf_eq_one, one_smul]
  have he : map^[t] u = u := (h ⟨u, hm⟩).trans
    (Function.IsFixedPt.iterate (show Function.IsFixedPt shift u from hu) b)
  rw [fixed_pow u hu] at he
  have hc := pow_eq_pow_iff_modEq.mp (constraint t b ((rel_iff p 4 t b).mp h))
  rw [ho, Nat.ModEq] at hc
  refine ⟨orderOf_dvd_iff_pow_eq_one.mpr ?_, by omega⟩
  simpa only [u, Pi.smul_apply, smul_eq_mul, mul_one] using congrFun he 0

private theorem count (d : ℕ) :
    4 / Nat.gcd 4 (if 2 ∣ d then d / 2 + 2 else d) =
      if 4 ∣ d then (if 8 ∣ d then 2 else 1) else 4 := by
  rw [Nat.gcd_rec]
  generalize he : (if 2 ∣ d then d / 2 + 2 else d) % 4 = t
  have ht : t < 4 := by rw [← he]; exact Nat.mod_lt _ (by decide)
  interval_cases t <;> split_ifs at * <;> first | omega | decide

theorem card (hp : ¬ p ∣ 8) :
    (B p 4).ncard = if 4 ∣ orderOf (2 : ZMod p) then
      (if 8 ∣ orderOf (2 : ZMod p) then 2 else 1) else 4 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hh : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp (hh.trans (by decide))
  have ho : orderOf (H p 4) = 4 := DucciPrimeOrder.full (by decide) hp
  let d := orderOf (2 : ZMod p)
  have hd : 0 < d := h2.isUnit.isOfFinOrder.orderOf_pos
  rw [← count d]
  by_cases h : 2 ∣ d
  · have hs : (2 : ZMod p)^(d / 2) = (-1)^1 := by
      have hh : ((2 : ZMod p)^(d / 2))^2 = 1 := by
        rw [← pow_mul, Nat.div_mul_cancel h]
        exact pow_orderOf_eq_one _
      rw [pow_one]
      refine (sq_eq_one_iff.mp hh).resolve_left ?_
      intro he
      have ht : d ∣ d / 2 := orderOf_dvd_iff_pow_eq_one.mpr he
      have := Nat.le_of_dvd (by omega : 0 < d / 2) ht
      omega
    have hf : First p 4 (2*(d/2)) (d/2+2) := by
      refine ⟨enough h2 hs, by omega, ?_⟩
      intro t b ht hr
      have hle : d ≤ t := Nat.le_of_dvd ht (necessary h2 ho hr).1
      omega
    rw [ite_eq_left h]
    exact DucciFullOrder.card hf ho
  · have hs : (2 : ZMod p)^d = (-1)^0 := by rw [pow_zero]; exact pow_orderOf_eq_one _
    have hf : First p 4 (2*d) d := by
      refine ⟨by simpa using enough h2 hs, by omega, ?_⟩
      intro t b ht hr
      obtain ⟨hdv, he⟩ := necessary h2 ho hr
      exact Nat.le_of_dvd ht ((Nat.prime_two.coprime_iff_not_dvd.mpr h).mul_dvd_of_dvd_of_dvd he hdv)
    rw [ite_eq_right h]
    exact DucciFullOrder.card hf ho

end DucciFour
