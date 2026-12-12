module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Finite

/-!
# The multiplicative order of three modulo signs


## Results and constructions

* `DucciSignedOrder.period_pos`
* `DucciSignedOrder.period_dvd_iff`
* `DucciSignedOrder.period_isLeast`
* `DucciSignedOrder.period_one`
-/

@[expose] public section
namespace DucciSignedOrder
noncomputable def period (m : ℕ) [NeZero m] (hm : Nat.Coprime 3 m) : ℕ :=
  orderOf ((ZMod.unitOfCoprime 3 hm : (ZMod m)ˣ) :
    (ZMod m)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod m)ˣ))

variable (m : ℕ) [NeZero m] (hm : Nat.Coprime 3 m)

theorem period_pos : 0 < period m hm :=
  orderOf_pos ((ZMod.unitOfCoprime 3 hm : (ZMod m)ˣ) :
    (ZMod m)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod m)ˣ))

theorem period_dvd_iff (e : ℕ) :
    period m hm ∣ e ↔ ∃ δ : ℕ, (3 : ZMod m) ^ e = (-1) ^ δ := by
  rw [period, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    ← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
  apply exists_congr
  intro δ
  rw [← Units.val_inj]
  simp [eq_comm]

theorem period_isLeast :
    IsLeast {e : ℕ | 0 < e ∧ ∃ δ : ℕ, (3 : ZMod m) ^ e = (-1) ^ δ} (period m hm) :=
  ⟨⟨period_pos m hm, (period_dvd_iff m hm _).mp dvd_rfl⟩,
    fun e he => Nat.le_of_dvd he.1 ((period_dvd_iff m hm e).mpr he.2)⟩

theorem period_one (h : Nat.Coprime 3 1) : period 1 h = 1 :=
  Nat.eq_one_of_dvd_one ((period_dvd_iff 1 h 1).mpr ⟨0, Subsingleton.elim _ _⟩)
end DucciSignedOrder
