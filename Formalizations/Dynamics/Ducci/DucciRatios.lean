module
public import Formalizations.Dynamics.Ducci.DucciRatioOrder
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Common phases via ratios of surviving coordinates and their orders


## Results and constructions

* `DucciRatios.one_add_ne_zero`
* `DucciRatios.T_pos`
* `DucciRatios.phase_iff`
-/

@[expose] public section
noncomputable section
namespace DucciRatios
open scoped Classical
variable {F : Type*} [Field F] {n : ℕ} {z : F}

def T (n : ℕ) (z : F) : ℕ :=
  ((Finset.range n).filter fun j => 1 + z ^ j ≠ 0).lcm fun j =>
    orderOf ((1 + z ^ j) / (1 + z) ^ j)

theorem one_add_ne_zero (hn : 3 ≤ n) (hz : IsPrimitiveRoot z n) : 1 + z ≠ 0 := by
  intro h
  apply hz.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega)
  rw [eq_neg_of_add_eq_zero_right h, neg_sq, one_pow]

theorem T_pos [Finite F] (hn : 3 ≤ n) (hz : IsPrimitiveRoot z n) : 0 < T n z := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro j hj
  exact mt orderOf_eq_zero_iff_eq_zero.mp
    (div_ne_zero (Finset.mem_filter.mp hj).2 (pow_ne_zero j (one_add_ne_zero hn hz)))

theorem phase_iff (hn : 3 ≤ n) (hz : IsPrimitiveRoot z n) (a b : ℕ) :
    (∀ w : F, w ^ n = 1 → 1 + w ≠ 0 → (1 + w) ^ a = w ^ b) ↔
      T n z ∣ a ∧ (1 + z) ^ a = z ^ b := by
  have : NeZero n := ⟨by omega⟩
  have hg := one_add_ne_zero hn hz
  have step (he : (1 + z) ^ a = z ^ b) (j : ℕ) :
      orderOf ((1 + z ^ j) / (1 + z) ^ j) ∣ a ↔ (1 + z ^ j) ^ a = (z ^ j) ^ b := by
    rw [orderOf_dvd_iff_pow_eq_one, div_pow, div_eq_one_iff_eq (pow_ne_zero a (pow_ne_zero j hg)),
      pow_right_comm (1 + z), he, pow_right_comm z]
  rw [T, Finset.lcm_dvd_iff]
  constructor
  · intro h
    have he := h z hz.pow_eq_one hg
    refine ⟨fun j hj => (step he j).mpr (h (z ^ j) ?_ (Finset.mem_filter.mp hj).2), he⟩
    rw [pow_right_comm, hz.pow_eq_one, one_pow]
  · rintro ⟨hd, he⟩ w hw hne
    obtain ⟨j, hj, rfl⟩ := hz.eq_pow_of_pow_eq_one hw
    exact (step he j).mp (hd j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hne⟩))
end DucciRatios
