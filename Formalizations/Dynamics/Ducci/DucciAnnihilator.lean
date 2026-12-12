module
public import Formalizations.Dynamics.Ducci.DucciIntrinsic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The annihilator of the periodic part in the cyclic polynomial quotient


## Results and constructions

* `DucciAnnihilator.pow_eval`
* `DucciAnnihilator.action_gen`
* `DucciAnnihilator.quotient_eq`
* `DucciAnnihilator.relation`
* `DucciAnnihilator.period`
* `DucciAnnihilator.zero_period`
* `DucciAnnihilator.shifts`
* `DucciAnnihilator.unit`
-/

@[expose] public section
noncomputable section
namespace DucciAnnihilator
open Papers.arxiv_2502_03345 DucciFitting

variable {m n : ℕ}

def cyclicIdeal (m n : ℕ) : Ideal (Polynomial (ZMod m)) :=
  Ideal.span {Polynomial.X ^ n - 1}

abbrev R (m n : ℕ) := Polynomial (ZMod m) ⧸ cyclicIdeal m n

def gen (m n : ℕ) : R m n := Ideal.Quotient.mk _ Polynomial.X
def S (m n : ℕ) : Module.End (ZMod m) (X m n) := shiftLinear

theorem pow_eval (A : Module.End (ZMod m) (X m n)) (k : ℕ) (x : X m n) :
    (A ^ k) x = A^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']

def action (m n : ℕ) : R m n →+* Module.End (ZMod m) (X m n) := by
  let f := (Polynomial.aeval (R := ZMod m) (S m n)).toRingHom
  refine Ideal.Quotient.lift _ f ?_
  have h : S m n ^ n = 1 := by
    ext x : 1
    rw [pow_eval]
    exact shift_iterate_self x
  have hh : cyclicIdeal m n ≤ RingHom.ker f := by
    rw [cyclicIdeal, Ideal.span_le, Set.singleton_subset_iff]
    change f (Polynomial.X ^ n - 1) = 0
    rw [_root_.map_sub, map_pow, map_one, sub_eq_zero]
    exact (congrArg (fun z => z ^ n) (Polynomial.aeval_X (R := ZMod m) (S m n))).trans h
  exact fun _ hx => hh hx

theorem action_gen : action m n (gen m n) = S m n := by
  exact Polynomial.aeval_X (R := ZMod m) (S m n)

def ann (v : X m n) : Ideal (R m n) where
  carrier := {u | action m n u v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u w hu hw
    change action m n u v = 0 at hu
    change action m n w v = 0 at hw
    change action m n (u + w) v = 0
    rw [_root_.map_add, LinearMap.add_apply, hu, hw, zero_add]
  smul_mem' := by
    intro u w hw
    change action m n w v = 0 at hw
    change action m n (u * w) v = 0
    rw [map_mul, Module.End.mul_apply, hw, _root_.map_zero]

theorem quotient_eq (v : X m n) (u w : R m n) :
    Ideal.Quotient.mk (ann v) u = Ideal.Quotient.mk (ann v) w ↔
      action m n u v = action m n w v := by
  rw [Ideal.Quotient.eq]
  change action m n (u-w) v = 0 ↔ _
  rw [_root_.map_sub, LinearMap.sub_apply, sub_eq_zero]

def xbar (v : X m n) := Ideal.Quotient.mk (ann v) (gen m n)

theorem relation (v : X m n) (a b : ℕ) :
    map^[a] v = shift^[b] v ↔ (1 + xbar v)^a = xbar v^b := by
  unfold xbar
  rw [← map_one (Ideal.Quotient.mk (ann v)), ← _root_.map_add, ← map_pow,
    ← map_pow, quotient_eq, map_pow, map_pow, _root_.map_add, map_one, action_gen,
    pow_eval, pow_eval]
  rfl

variable [NeZero m]

theorem period (x : X m n) : per x = orderOf (1 + xbar (proj x)) := by
  apply eq_of_forall_dvd
  intro t
  have hr := relation (proj x) t 0
  rw [pow_zero, Function.iterate_zero_apply] at hr
  rw [orderOf_dvd_iff_pow_eq_one, ← hr]
  have hx := (mem_cycleSubgroup_iff_len_eq_zero _).mp (lands x)
  have he := map_iterate_add_eq_iff_per_dvd (d := t) hx.le
  simpa only [zero_add, Function.iterate_zero_apply, proj, per_map_iterate] using he.symm

theorem zero_period (x : X m n) (hx : proj x = 0) : per x = 1 := by
  rw [← per_map_iterate (T m n) x, show map^[T m n] x = 0 from hx, per_zero]

theorem shifts (x : X m n) (b : ℕ) :
    (∃ t > 0, map^[t] (proj x) = shift^[b] (proj x)) ↔
      xbar (proj x) ^ b ∈ Submonoid.powers (1 + xbar (proj x)) := by
  constructor
  · rintro ⟨t, _, h⟩
    exact ⟨t, (relation _ _ _).mp h⟩
  · rintro ⟨t, ht⟩
    refine ⟨per x + t, Nat.add_pos_left (per_pos x) _, (relation _ _ _).mpr ?_⟩
    rw [pow_add, period x, pow_orderOf_eq_one, one_mul]
    exact ht

theorem unit (x : X m n) : IsUnit (1 + xbar (proj x)) := by
  let d := 1 + xbar (proj x)
  have he : d ^ per x = 1 := by rw [period x]; exact pow_orderOf_eq_one d
  have hh : d ^ (per x - 1) * d = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (per_pos x), he]
  exact ⟨⟨d, d ^ (per x - 1), by rw [← pow_succ', Nat.sub_add_cancel (per_pos x), he], hh⟩, rfl⟩

end DucciAnnihilator
