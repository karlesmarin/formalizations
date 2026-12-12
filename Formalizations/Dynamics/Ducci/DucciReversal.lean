module
public import Formalizations.Dynamics.Ducci.DucciIntrinsic
public import Formalizations.Dynamics.Ducci.DucciTupleSmith
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Reversal of periodic tuples and its restriction on possible returns


## Results and constructions

* `DucciReversal.commute`
* `DucciReversal.D_pow`
* `DucciReversal.H_pow`
* `DucciReversal.rev_shift`
* `DucciReversal.rev_map`
* `DucciReversal.rev_cycle`
* `DucciReversal.constraint`
-/

@[expose] public section
noncomputable section
namespace DucciReversal
open Papers.arxiv_2502_03345 DucciFitting

variable {m n : ℕ} [NeZero m]

def D (m n : ℕ) [NeZero m] : Equiv.Perm (cycleSubgroup m n) :=
  Equiv.ofBijective p bijective

def H (m n : ℕ) [NeZero m] : Equiv.Perm (cycleSubgroup m n) :=
  Equiv.ofBijective (fun x => ⟨shift x.val, by
    rw [← shiftZPow_one]
    exact shiftZPow_mem_cycleSubgroup x.property _⟩)
    (by
      rw [Function.Bijective, ← Finite.injective_iff_surjective, and_self]
      intro x y he
      apply Subtype.ext
      exact shiftPerm.injective (congrArg Subtype.val he))

theorem commute : Commute (D m n) (H m n) := by
  ext x : 1
  exact Subtype.ext (map_shift x.val)

theorem D_pow (x : cycleSubgroup m n) (t : ℕ) :
    ((D m n ^ t) x).val = map^[t] x.val := by
  rw [Equiv.Perm.coe_pow]
  exact DucciIntrinsic.p_iterate_val x t

theorem H_pow (x : cycleSubgroup m n) (t : ℕ) :
    ((H m n ^ t) x).val = shift^[t] x.val := by
  rw [Equiv.Perm.coe_pow]
  have hs : Function.Semiconj (fun z : cycleSubgroup m n => z.val) (H m n) shift :=
    fun _ => rfl
  exact hs.iterate_right t x

variable [NeZero n]
def rev (x : X m n) : X m n := fun i => x (-i)

omit [NeZero m] in
theorem rev_shift (x : X m n) (t : ℕ) :
    shift^[t] (rev (shift^[t] x)) = rev x := by
  funext i
  rw [shift_iterate_apply, rev, shift_iterate_apply, rev]
  simp [add_comm]

omit [NeZero m] in
theorem rev_map (x : X m n) (t : ℕ) :
    map^[t] (rev x) = shift^[t] (rev (map^[t] x)) := by
  have one (y : X m n) : map (rev y) = shift (rev (map y)) := by
    funext i
    simp [rev, add_comm]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih,
      (Function.Commute.iterate_right (map_shift (n := n) (R := ZMod m)) t) _,
      one, ← Function.iterate_succ_apply, Function.iterate_succ_apply' map]

theorem rev_cycle (x : cycleSubgroup m n) : rev x.val ∈ cycleSubgroup m n := by
  have h : map^[maxPer m n] (rev x.val) = shiftZPow (maxPer m n : ℤ) (rev x.val) := by
    rw [rev_map, (mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp x.property, shiftZPow_ofNat]
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  exact ⟨_, Nat.mul_pos (maxPer_pos m n) (NeZero.pos n), DucciTupleSmith.periodic_return _ h⟩

theorem constraint (a b : ℕ) (h : D m n ^ a = H m n ^ b) :
    H m n ^ (2 * b) = H m n ^ a := by
  have ret (y : cycleSubgroup m n) : map^[a] y.val = shift^[b] y.val := by
    rw [← D_pow, ← H_pow, h]
  ext x : 1
  apply Subtype.ext
  rw [H_pow, H_pow]
  let y : cycleSubgroup m n := ⟨rev x.val, rev_cycle x⟩
  have hy : rev y.val = x.val := by funext i; simp [y, rev]
  have eq : map^[a] (rev y.val) = shift^[b] (rev y.val) := by rw [hy, ret]
  rw [rev_map, ret] at eq
  rw [← hy, two_mul, Function.iterate_add_apply, ← eq,
    ← Function.iterate_add_apply, Nat.add_comm b a, Function.iterate_add_apply, rev_shift]

end DucciReversal
