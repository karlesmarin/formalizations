module
public import Formalizations.Dynamics.Ducci.DucciIntrinsic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Weighted coordinates and divisibility when the modulus divides the length


## Results and constructions

* `DucciWeight.shift_wt`
* `DucciWeight.shift_pow_wt`
* `DucciWeight.map_wt`
* `DucciWeight.map_pow_wt`
* `DucciWeight.wt_map_cycle`
* `DucciWeight.wt_cycle`
* `DucciWeight.derivative`
* `DucciWeight.wt_smul`
* `DucciWeight.divides`
-/

@[expose] public section
namespace DucciWeight
open Papers.arxiv_2502_03345 DucciFitting

variable {m n : ℕ}

def wt (x : X m n) : X m n := fun i => (i.val : ZMod m) * x i

theorem shift_wt (hm : m ∣ n) (x : X m n) :
    shift (wt x) = wt (shift x) + shift x := by
  funext i
  have hc : (((i.val + 1) % n : ℕ) : ZMod m) = (i.val : ZMod m) + 1 := by
    rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_modEq _ _).of_dvd hm
  simp only [shift_apply_mk, wt, Pi.add_apply, hc, add_mul, one_mul]

theorem shift_pow_wt (hm : m ∣ n) (x : X m n) (t : ℕ) :
    shift^[t] (wt x) = wt (shift^[t] x) + (t : ZMod m) • (shift^[t] x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, shift_add, shift_wt hm, shift_smul,
      Function.iterate_succ_apply' shift, Nat.cast_succ, add_smul, one_smul,
      add_assoc, add_comm (shift (shift^[t] x))]

theorem map_wt (hm : m ∣ n) (x : X m n) :
    map (wt x) = wt (map x) + shift x := by
  rw [map_eq_add_shift, shift_wt hm, ← add_assoc]
  funext i
  simp only [wt, Pi.add_apply, map_apply_eq_add_shift, mul_add]

theorem map_pow_wt (hm : m ∣ n) (x : X m n) (t : ℕ) :
    map^[t] (wt (map x)) =
      wt (map (map^[t] x)) + (t : ZMod m) • shift (map^[t] x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Papers.arxiv_2502_03345.map_add, map_wt hm,
      Papers.arxiv_2502_03345.map_smul, map_shift, Function.iterate_succ_apply' map,
      Nat.cast_succ, add_smul, one_smul, add_assoc, add_comm (shift (map (map^[t] x)))]

variable [NeZero m]

theorem wt_map_cycle (hm : m ∣ n) (x : cycleSubgroup m n) :
    wt (map x.val) ∈ cycleSubgroup m n := by
  have hp := (mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp x.property
  have h : map^[maxPer m n * m] x.val = x.val := by
    rw [Function.iterate_mul]
    exact Function.IsFixedPt.iterate (show Function.IsFixedPt (map^[maxPer m n]) x.val from hp) m
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  refine ⟨_, Nat.mul_pos (maxPer_pos m n) (NeZero.pos m), ?_⟩
  rw [map_pow_wt hm, h, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_smul, add_zero]

theorem wt_cycle (hm : m ∣ n) (x : cycleSubgroup m n) :
    wt x.val ∈ cycleSubgroup m n := by
  obtain ⟨y, rfl⟩ := (bijective (m := m) (n := n)).surjective x
  exact wt_map_cycle hm y

theorem derivative (hm : m ∣ n) {a b : ℕ}
    (h : ∀ x : cycleSubgroup m n, map^[a] x.val = shift^[b] x.val)
    (x : cycleSubgroup m n) :
    (a : ZMod m) • shift x.val = (b : ZMod m) • map x.val := by
  have he : map^[a] (wt (map x.val)) = shift^[b] (wt (map x.val)) :=
    h ⟨_, wt_map_cycle hm x⟩
  rw [map_pow_wt hm, shift_pow_wt hm, h x,
    (Function.Commute.iterate_right (map_shift (n := n) (R := ZMod m)) b) _,
    add_right_inj] at he
  apply (show Function.Injective (shift : X m n → X m n) from shiftPerm.injective).iterate b
  rw [shift_iterate_smul, shift_iterate_smul, ← Function.iterate_succ_apply,
    Function.iterate_succ_apply']
  exact he

omit [NeZero m] in
theorem wt_smul (c : ZMod m) (x : X m n) : wt (c • x) = c • wt x := by
  funext i
  exact mul_left_comm _ _ _

theorem divides [Fact m.Prime] (hm : m ∣ n) {a b : ℕ}
    (h : ∀ x : cycleSubgroup m n, map^[a] x.val = shift^[b] x.val)
    (x : cycleSubgroup m n) (hx : x.val ≠ 0) : m ∣ a ∧ m ∣ b := by
  have he := derivative hm h x
  have hw := congrArg wt he
  rw [wt_smul, wt_smul] at hw
  have hd : (a : ZMod m) • shift (wt x.val) = (b : ZMod m) • map (wt x.val) :=
    derivative hm h ⟨_, wt_cycle hm x⟩
  rw [shift_wt hm, map_wt hm, smul_add, smul_add, hw, add_right_inj] at hd
  have hz : (b : ZMod m) • x.val = 0 := by
    rw [map_eq_add_shift, smul_add, hd] at he
    exact (add_right_cancel (he.symm.trans (zero_add _).symm))
  have cancel {c : ZMod m} {v : X m n} (hv : v ≠ 0) (hcv : c • v = 0) : c = 0 := by
    by_contra hn
    apply hv
    funext i
    exact (mul_eq_zero.mp (show c * v i = 0 from congrFun hcv i)).resolve_left hn
  have hb := cancel hx hz
  rw [hb, zero_smul] at hd
  have hs : shift x.val ≠ 0 := fun hh =>
    hx (shiftPerm.injective (hh.trans shift_zero.symm))
  have ha := cancel hs hd
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp ha, (ZMod.natCast_eq_zero_iff _ _).mp hb⟩

end DucciWeight
