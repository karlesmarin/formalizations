module
public import Formalizations.Dynamics.Ducci.FormalPapers.Cycles
public import Formalizations.Dynamics.Ducci.DucciTransientComplete

/-!
# Decomposition into nilpotent and periodic parts for modular Ducci tuples


## Results and constructions

* `DucciFitting.on_cycle`
* `DucciFitting.lands`
* `DucciFitting.conjugacy`
* `DucciFitting.nilpotent`
* `DucciFitting.bijective`
* `DucciFitting.spectrum`
* `DucciFitting.split`
-/

@[expose] public section
noncomputable section
namespace DucciFitting
open Papers.arxiv_2502_03345
open scoped Classical

variable {m n : ℕ} [NeZero m]
abbrev X (m n : ℕ) := Fin n → ZMod m
def T (m n : ℕ) [NeZero m] := (maxLen m n + 1) * maxPer m n
def proj (x : X m n) := map^[T m n] x

theorem on_cycle (x : X m n) (hx : x ∈ cycleSubgroup m n) : proj x = x := by
  have h := (mem_cycleSubgroup_iff_iterate_maxPer_eq x).mp hx
  unfold proj T
  rw [Nat.mul_comm, Function.iterate_mul]
  generalize maxLen m n + 1 = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h]

theorem lands (x : X m n) : proj x ∈ cycleSubgroup m n := by
  have le : maxLen m n ≤ T m n :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (maxPer_pos m n))
  unfold proj
  rw [← Nat.sub_add_cancel le, Nat.add_comm, Function.iterate_add_apply]
  exact map_iterate_maxLen_mem_cycleSubgroup _

def nil (m n : ℕ) [NeZero m] : AddSubgroup (X m n) where
  carrier := {x | proj x = 0}
  zero_mem' := map_iterate_zero _
  add_mem' := by
    intro x y hx hy
    change proj x = 0 at hx
    change proj y = 0 at hy
    change proj (x + y) = 0
    exact (map_iterate_add _ x y).trans (by rw [show map^[T m n] x = 0 from hx,
      show map^[T m n] y = 0 from hy, zero_add])
  neg_mem' := by
    intro x hx
    change map^[T m n] x = 0 at hx
    change map^[T m n] (-x) = 0
    rw [← zero_sub, map_iterate_sub, map_iterate_zero, hx, sub_zero]

def split (m n : ℕ) [NeZero m] : X m n ≃ nil m n × cycleSubgroup m n where
  toFun x := (⟨x - proj x, by
    change map^[T m n] (x - proj x) = 0
    rw [map_iterate_sub]
    exact sub_eq_zero.mpr (on_cycle _ (lands x)).symm⟩, ⟨proj x, lands x⟩)
  invFun z := z.1.val + z.2.val
  left_inv x := sub_add_cancel _ _
  right_inv z := by
    have eq : proj (z.1.val + z.2.val) = z.2.val := by
      calc
        _ = proj z.1.val + proj z.2.val := map_iterate_add _ _ _
        _ = _ := by rw [show proj z.1.val = 0 from z.1.property,
          on_cycle _ z.2.property, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      exact (congrArg (fun w => z.1.val + z.2.val - w) eq).trans (add_sub_cancel_right _ _)
    · exact Subtype.ext eq

def a (x : nil m n) : nil m n := ⟨map x.val, by
  change map^[T m n] (map x.val) = 0
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
    show map^[T m n] x.val = 0 from x.property, Papers.arxiv_2502_03345.map_zero]⟩

def p (x : cycleSubgroup m n) : cycleSubgroup m n := ⟨map x.val, by
  rw [mem_cycleSubgroup_iff_iterate_maxPer_eq, ← Function.iterate_succ_apply,
    Function.iterate_succ_apply', (mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp x.property]⟩

theorem conjugacy (x : X m n) :
    split m n (map x) = (a (split m n x).1, p (split m n x).2) := by
  have h : proj (map x) = map (proj x) := by
    unfold proj
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  apply Prod.ext
  · apply Subtype.ext
    change map x - proj (map x) = map (x - proj x)
    rw [h, Papers.arxiv_2502_03345.map_sub]
  · exact Subtype.ext h

theorem nilpotent (x : nil m n) : a^[T m n] x = 0 := by
  apply Subtype.ext
  have h : ∀ r : ℕ, (a^[r] x).val = map^[r] x.val := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' map]
      exact congrArg map ih
  exact (h _).trans x.property

theorem bijective : Function.Bijective (p (m := m) (n := n)) := by
  have h : ∀ x : cycleSubgroup m n, p^[maxPer m n] x = x := by
    intro x
    apply Subtype.ext
    have e : ∀ r : ℕ, (p^[r] x).val = map^[r] x.val := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply' map]
        exact congrArg map ih
    exact (e _).trans ((mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp x.property)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (maxPer_pos m n).ne'
  rw [hk] at h
  refine ⟨fun x y eq => ?_, fun x => ⟨p^[k] x, ?_⟩⟩
  · have hx := h x
    rw [Function.iterate_succ_apply, eq, ← Function.iterate_succ_apply, h] at hx
    exact hx.symm
  · exact (Function.iterate_succ_apply' p k x).symm.trans (h x)

open DucciTransientComplete

theorem spectrum (m n : ℕ) [NeZero m] (t d : ℕ) :
    Nat.card (JointSpectrum (split m n) a p t d) =
      Q (nil m n) a t * C (cycleSubgroup m n) p d :=
  ducci_joint_spectrum (split m n) map a p conjugacy ⟨T m n, nilpotent⟩ bijective t d

end DucciFitting
