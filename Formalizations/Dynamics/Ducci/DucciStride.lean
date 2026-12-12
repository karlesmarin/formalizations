module
public import Formalizations.Dynamics.Ducci.DucciIntrinsic

/-!
# Transport of periodic relations along a stride under a Frobenius identity


## Results and constructions

* `DucciStride.at_zero`
* `DucciStride.shift_slice`
* `DucciStride.onto`
* `DucciStride.shift_powers`
* `DucciStride.map_powers`
* `DucciStride.restrict_cycle`
* `DucciStride.lift_cycle`
* `DucciStride.scale`
* `DucciStride.descend`
-/

@[expose] public section
noncomputable section
namespace DucciStride
open Papers.arxiv_2502_03345 DucciFitting

variable {m q r : ℕ} [NeZero m] [NeZero q] [NeZero r]

def Rel (m n a b : ℕ) [NeZero m] :=
  ∀ x : cycleSubgroup m n, map^[a] x.val = shift^[b] x.val

def slice (j : Fin (q*r)) (x : X m (q*r)) : X m r :=
  fun i => (shift^[q*i.val] x) j

omit [NeZero m] [NeZero q] in
theorem at_zero (j : Fin (q*r)) (x : X m (q*r)) : slice j x 0 = x j := by
  simp [slice]

omit [NeZero m] [NeZero q] [NeZero r] in
theorem shift_slice (j : Fin (q*r)) (x : X m (q*r)) :
    slice j (shift^[q] x) = shift (slice j x) := by
  funext i
  rw [shift_apply_mk]
  change shift^[q*i.val] (shift^[q] x) j = shift^[q*((i.val+1)%r)] x j
  rw [← Function.iterate_add_apply, ← Nat.mul_succ, Nat.succ_eq_add_one]
  by_cases h : i.val + 1 < r
  · rw [Nat.mod_eq_of_lt h]
  · rw [show i.val + 1 = r by omega, Nat.mod_self, mul_zero,
      shift_iterate_self, Function.iterate_zero_apply]

omit [NeZero m] in
theorem onto (y : X m r) : ∃ x : X m (q*r), slice 0 x = y := by
  let x : X m (q*r) := fun j => y (Fin.ofNat r (j.val / q))
  refine ⟨x, ?_⟩
  funext i
  have lt : q*i.val < q*r := Nat.mul_lt_mul_of_pos_left i.isLt (NeZero.pos q)
  rw [slice, shift_iterate_apply_mk]
  unfold x
  congr 1
  apply Fin.ext
  change (((0 + q*i.val) % (q*r)) / q) % r = i.val
  rw [zero_add, Nat.mod_eq_of_lt lt, Nat.mul_div_cancel_left _ (NeZero.pos q),
    Nat.mod_eq_of_lt i.isLt]

omit [NeZero m] [NeZero q] [NeZero r] in
theorem shift_powers (j : Fin (q*r)) (x : X m (q*r)) (t : ℕ) :
    slice j (shift^[q*t] x) = shift^[t] (slice j x) := by
  rw [Function.iterate_mul]
  exact (show Function.Semiconj (slice j) (shift^[q]) shift from shift_slice j).iterate_right t x

variable (hf : ∀ x : X m (q*r), map^[q] x = x + shift^[q] x)
include hf

omit [NeZero m] [NeZero q] [NeZero r] in
theorem map_powers (j : Fin (q*r)) (x : X m (q*r)) (t : ℕ) :
    slice j (map^[q*t] x) = map^[t] (slice j x) := by
  have hs : Function.Semiconj (slice (m := m) j) (map^[q]) map := by
    intro v
    rw [hf, map_eq_add_shift, ← shift_slice]
    funext i
    simp only [slice, shift_iterate_add, Pi.add_apply]
  rw [Function.iterate_mul]
  exact hs.iterate_right t x

omit [NeZero q] [NeZero r] in
theorem restrict_cycle (j : Fin (q*r)) (x : cycleSubgroup m (q*r)) :
    slice j x.val ∈ cycleSubgroup m r := by
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  refine ⟨_, maxPer_pos m (q*r), ?_⟩
  have hx := (mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp x.property
  rw [← map_powers hf, Nat.mul_comm q (maxPer m (q*r)), Function.iterate_mul]
  exact congrArg (slice j) (Function.IsFixedPt.iterate
    (show Function.IsFixedPt (map^[maxPer m (q*r)]) x.val from hx) q)

theorem lift_cycle (y : cycleSubgroup m r) :
    ∃ x : cycleSubgroup m (q*r), slice 0 x.val = y.val := by
  obtain ⟨v, hv⟩ := onto (q := q) y.val
  let t := maxPer m r * (maxLen m (q*r) + 1)
  have ht : maxLen m (q*r) ≤ q*t := by
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (maxPer_pos m r)).trans
      (Nat.le_mul_of_pos_left _ (NeZero.pos q)))
  refine ⟨⟨map^[q*t] v, (DucciIntrinsic.iterate_mem_cycleSubgroup_iff _ _).mpr
    ((len_le_maxLen v).trans ht)⟩, ?_⟩
  change slice 0 (map^[q*t] v) = y.val
  rw [map_powers hf, hv]
  unfold t
  rw [Function.iterate_mul]
  exact Function.IsFixedPt.iterate (show Function.IsFixedPt (map^[maxPer m r]) y.val from
    (mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp y.property) _

theorem scale (a b : ℕ) : Rel m (q*r) (q*a) (q*b) ↔ Rel m r a b := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := lift_cycle hf y
    rw [← hx, ← map_powers hf, ← shift_powers, h x]
  · intro h x
    funext j
    have e := h ⟨slice j x.val, restrict_cycle hf j x⟩
    change map^[a] (slice j x.val) = shift^[b] (slice j x.val) at e
    rw [← map_powers hf, ← shift_powers] at e
    simpa only [at_zero] using congrFun e 0

omit [NeZero q] in
theorem descend (x : cycleSubgroup m (q*r)) (hx : x.val ≠ 0) :
    ∃ y : cycleSubgroup m r, y.val ≠ 0 := by
  by_contra! h
  apply hx
  funext j
  have e : slice j x.val = 0 := h ⟨_, restrict_cycle hf j x⟩
  simpa only [at_zero, Pi.zero_apply] using congrFun e 0

end DucciStride
