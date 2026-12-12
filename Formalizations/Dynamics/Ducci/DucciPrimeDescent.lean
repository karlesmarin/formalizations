module
public import Formalizations.Dynamics.Ducci.DucciStride
public import Formalizations.Dynamics.Ducci.DucciWeight

/-!
# Descent through prime-power factors of the length under a Frobenius identity


## Results and constructions

* `DucciPrimeDescent.decompose`
* `DucciPrimeDescent.ramification`
-/

@[expose] public section
namespace DucciPrimeDescent
open Papers.arxiv_2502_03345 DucciFitting DucciStride

variable {p r : ℕ} [Fact p.Prime] [NeZero r]
variable (hf : ∀ {n : ℕ} [NeZero n] (x : X p n), map^[p] x = x + shift^[p] x)
include hf

theorem decompose (k : ℕ) {n : ℕ} (hn : n = p^k * r)
    (hx : ∃ x : cycleSubgroup p n, x.val ≠ 0) (a b : ℕ) :
    Rel p n a b ↔ ∃ u v, a = p^k * u ∧ b = p^k * v ∧ Rel p r u v := by
  induction k generalizing n a b with
  | zero =>
    simp only [pow_zero, one_mul] at hn ⊢
    subst n
    simp
  | succ k ih =>
    rw [pow_succ', Nat.mul_assoc] at hn
    subst n
    obtain ⟨x, hx⟩ := hx
    have hs := descend (q := p) (r := p^k * r) hf x hx
    constructor
    · intro h
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := DucciWeight.divides (dvd_mul_right p _) h x hx
      have h' := (scale (q := p) (r := p^k * r) hf a' b').mp h
      obtain ⟨u, v, rfl, rfl, hu⟩ := (ih rfl hs a' b').mp h'
      exact ⟨u, v, by rw [pow_succ', Nat.mul_assoc], by rw [pow_succ', Nat.mul_assoc], hu⟩
    · rintro ⟨u, v, rfl, rfl, hu⟩
      rw [pow_succ', Nat.mul_assoc p (p^k) u, Nat.mul_assoc p (p^k) v]
      apply (scale (q := p) (r := p^k * r) hf _ _).mpr
      exact (ih rfl hs _ _).mpr ⟨u, v, rfl, rfl, hu⟩

theorem ramification (k : ℕ) {n : ℕ} (hn : n = p^k * r)
    (hx : ∃ x : cycleSubgroup p n, x.val ≠ 0) (a b : ℕ) :
    Rel p n a b ↔ p^k ∣ a ∧ p^k ∣ b ∧ Rel p r (a / p^k) (b / p^k) := by
  rw [decompose hf k hn hx]
  have hp := pow_pos (Fact.out : p.Prime).pos k
  constructor
  · rintro ⟨u, v, rfl, rfl, hu⟩
    rw [Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, hu⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨_, _, (Nat.mul_div_cancel' ha).symm, (Nat.mul_div_cancel' hb).symm, h⟩

end DucciPrimeDescent
