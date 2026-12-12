module
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The least admissible multiple and the order of a cyclic intersection


## Results and constructions

* `DucciRatioOrder.first`
-/

@[expose] public section
namespace DucciRatioOrder

theorem first {F : Type*} [Field F] [Finite F] {n T : ℕ} (ht : 0 < T)
    {g z : F} (hg : g ≠ 0) (hz : IsPrimitiveRoot z n) (hn : 0 < n) :
    let L := orderOf (g ^ T)
    let A := T * (L / Nat.gcd n L)
    0 < A ∧ (∃ b : ℕ, g ^ A = z ^ b ∧ n / Nat.gcd n b = Nat.gcd n L) ∧
      (∀ a b : ℕ, T ∣ a → g ^ a = z ^ b → A ∣ a) := by
  intro L A
  have : NeZero n := ⟨hn.ne'⟩
  have hL : L ≠ 0 := mt orderOf_eq_zero_iff_eq_zero.mp (pow_ne_zero T hg)
  have hq : orderOf ((g ^ T) ^ n) = L / Nat.gcd n L := by
    rw [orderOf_pow' _ hn.ne', Nat.gcd_comm n L]
  have ho : orderOf (g ^ A) = Nat.gcd n L := by
    unfold A
    rw [pow_mul]
    exact orderOf_pow_orderOf_div hL (Nat.gcd_dvd_right n L)
  refine ⟨Nat.mul_pos ht (Nat.div_pos (Nat.le_of_dvd hL.bot_lt (Nat.gcd_dvd_right n L))
    (Nat.gcd_pos_of_pos_left L hn)), ?_, ?_⟩
  · have hroot : (g ^ A) ^ n = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (ho.symm ▸ Nat.gcd_dvd_left n L)
    obtain ⟨b, _, hb⟩ := hz.eq_pow_of_pow_eq_one hroot
    refine ⟨b, hb.symm, ?_⟩
    rw [(hz.pow_div_gcd b (Nat.gcd_pos_of_pos_left b hn).ne').eq_orderOf, hb, ho]
  · rintro a b ⟨r, rfl⟩ he
    apply Nat.mul_dvd_mul_left
    rw [← hq, orderOf_dvd_iff_pow_eq_one, pow_right_comm, ← pow_mul g T r, he,
      pow_right_comm z, hz.pow_eq_one, one_pow]

end DucciRatioOrder
