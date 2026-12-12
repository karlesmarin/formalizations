module
public import Formalizations.Dynamics.Ducci.DucciPrimeReturn

import Mathlib.FieldTheory.Finite.Basic

/-!
# Testing shift relations after raising to an exponent coprime to the length


## Results and constructions

* `DucciProjected.test`
-/

@[expose] public section
namespace DucciProjected
open DucciRadical DucciReturn DucciReversal

theorem test {p n t : ℕ} [Fact p.Prime] [NeZero n] {F : Type*} [Field F] [CharP F p]
    {z : F} (hz : IsPrimitiveRoot z n) (hp : Nat.Coprime p n)
    (ht : 0 < t) (hc : Nat.Coprime t n) (b : Fin n) :
    b ∈ B p n ↔ ∃ a : ℕ, 0 < a ∧ ∀ w : F, w^n = 1 → 1+w ≠ 0 →
      ((1+w)^t)^a = w^(t*b.val) := by
  have he := DucciFourier.rel (ZMod.castHom (dvd_refl p) F) hz hp
  constructor
  · rintro ⟨a,ha,hr⟩
    refine ⟨a,ha, fun w hw hs => ?_⟩
    rw [pow_right_comm, (he a _).mp hr w hw hs, Nat.mul_comm t, pow_mul]
  · rintro ⟨a,ha,h⟩
    let r := t^(n.totient - 1)
    have hr : 0 < r := pow_pos ht _
    have hi : t*r ≡ 1 [MOD n] := by
      unfold r
      rw [← pow_succ', Nat.sub_add_cancel (Nat.totient_pos.mpr (NeZero.pos n))]
      exact Nat.ModEq.pow_totient hc
    refine ⟨t*a*r, Nat.mul_pos (Nat.mul_pos ht ha) hr, (he _ _).mpr ?_⟩
    intro w hw hs
    rw [pow_mul, pow_mul, h w hw hs, ← pow_mul, Nat.mul_right_comm t]
    have hw' : w^(t*r) = w^1 := by
      conv => lhs; rw [← Nat.mod_add_div (t*r) n, pow_add, pow_mul, hw, one_pow, mul_one]
      conv => rhs; rw [← Nat.mod_add_div 1 n, pow_add, pow_mul, hw, one_pow, mul_one]
      rw [show t*r%n = 1%n from hi]
    rw [pow_mul, hw', pow_one]
end DucciProjected
