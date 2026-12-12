module
public import Formalizations.Dynamics.Ducci.DucciAddLift
public import Formalizations.Dynamics.Ducci.DucciReduce

/-!
# Lifting periodic relations from a prime power to the next exponent


## Results and constructions

* `DucciLocalLift.pow_err`
* `DucciLocalLift.rel_iff`
* `DucciLocalLift.scale`
* `DucciLocalLift.lift`
* `DucciLocalLift.trivial_lift`
-/

@[expose] public section
noncomputable section
namespace DucciLocalLift
open Papers.arxiv_2502_03345 DucciFitting DucciStride DucciReduce DucciAddLift

variable {m n a b : ℕ} [NeZero m]

def err (m n a b : ℕ) [NeZero m] : AddMonoid.End (cycleSubgroup m n) where
  toFun x := ⟨shiftZPow (-(b : ℤ)) (map^[a] x.val), shiftZPow_mem_cycleSubgroup
    ((DucciIntrinsic.iterate_mem_cycleSubgroup_iff x.val a).mpr
      (by rw [(mem_cycleSubgroup_iff_len_eq_zero _).mp x.property]; exact Nat.zero_le _)) _⟩
  map_zero' := by
    apply Subtype.ext
    change shiftZPow _ (map^[a] (0 : X m n)) = 0
    rw [map_iterate_zero, shiftZPow_zero_vec]
  map_add' x y := by
    apply Subtype.ext
    change shiftZPow (-(b : ℤ)) (map^[a] (x.val + y.val)) =
      shiftZPow _ (map^[a] x.val) + shiftZPow _ (map^[a] y.val)
    rw [map_iterate_add, shiftZPow_add_vec]

theorem pow_err (x : cycleSubgroup m n) (k : ℕ) :
    ((err m n a b ^ k) x).val =
      shiftZPow (-((k*b : ℕ) : ℤ)) (map^[k*a] x.val) := by
  induction k with
  | zero => simp [shiftZPow_zero]
  | succ k ih =>
    rw [pow_succ']
    change shiftZPow (-(b : ℤ)) (map^[a] ((err m n a b ^ k) x).val) = _
    rw [ih, map_iterate_shiftZPow, ← shiftZPow_add, ← Function.iterate_add_apply,
      Nat.succ_mul, Nat.succ_mul, Nat.add_comm a, Nat.cast_add, neg_add_rev]

theorem rel_iff : Rel m n a b ↔ err m n a b = 1 := by
  constructor
  · intro h
    ext x : 1
    apply Subtype.ext
    change shiftZPow (-(b : ℤ)) (map^[a] x.val) = x.val
    rw [h x, ← shiftZPow_ofNat, shiftZPow_neg_cancel]
  · intro h x
    have e : shiftZPow (-(b : ℤ)) (map^[a] x.val) = x.val :=
      congrArg Subtype.val (DFunLike.congr_fun h x)
    rw [← shiftZPow_ofNat]
    exact (shiftZPow_bijective (-(b : ℤ))).injective (e.trans (shiftZPow_neg_cancel _ _).symm)

theorem scale (k : ℕ) (h : Rel m n a b) : Rel m n (k*a) (k*b) := by
  rw [rel_iff] at h ⊢
  have eq : err m n (k*a) (k*b) = err m n a b ^ k := by
    ext x : 1
    exact Subtype.ext (pow_err x k).symm
  rw [eq, h, one_pow]

theorem lift {p : ℕ} [NeZero p] (k : ℕ) (h : Rel p n a b) :
    Rel (p^(k+1)) n (p^k*a) (p^k*b) := by
  let M := p^(k+1)
  have hd : p ∣ M := dvd_pow_self p (Nat.succ_ne_zero k)
  have near : Near (err M n a b) p := by
    intro x
    apply cycle_multiple hd
    change castTuple hd ((err M n a b x).val - x.val) = 0
    rw [_root_.map_sub, sub_eq_zero]
    change castTuple hd (shiftZPow (-(b : ℤ)) (map^[a] x.val)) = castTuple hd x.val
    have hr : map^[a] (castTuple hd x.val) = shift^[b] (castTuple hd x.val) :=
      h ⟨_, cycle_cast hd x⟩
    rw [← shiftZPow_castTuple, ← map_iterate_castTuple, hr, ← shiftZPow_ofNat,
      shiftZPow_neg_cancel]
  have hz (x : cycleSubgroup M n) : M • x = 0 := by
    apply Subtype.ext
    change M • x.val = 0
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  rw [rel_iff]
  refine Eq.trans ?_ (DucciAddLift.identity near k hz)
  ext x : 1
  exact Subtype.ext (pow_err x _).symm

theorem trivial_lift {p : ℕ} [NeZero p] (k : ℕ)
    (h : ∀ x : cycleSubgroup p n, x.val = 0) : Rel (p^(k+1)) n a b := by
  let M := p^(k+1)
  have hd : p ∣ M := dvd_pow_self p (Nat.succ_ne_zero k)
  have hm (x : cycleSubgroup M n) : ∃ y : cycleSubgroup M n, x = p • y :=
    cycle_multiple hd x (h ⟨_, cycle_cast hd x⟩)
  have hp (j : ℕ) (x : cycleSubgroup M n) : ∃ y : cycleSubgroup M n, x = p^j • y := by
    induction j generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ j ih =>
      obtain ⟨z, rfl⟩ := hm x
      obtain ⟨y, rfl⟩ := ih z
      exact ⟨y, by rw [pow_succ', mul_smul]⟩
  intro x
  obtain ⟨y, rfl⟩ := hp (k+1) x
  have he : (M • y.val) = 0 := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  change map^[a] (M • y.val) = shift^[b] (M • y.val)
  rw [he, map_iterate_zero, ← shiftZPow_ofNat, shiftZPow_zero_vec]

end DucciLocalLift
