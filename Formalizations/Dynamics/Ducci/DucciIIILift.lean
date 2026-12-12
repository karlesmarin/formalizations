module
public import Formalizations.Dynamics.Ducci.DucciIIIKummer

/-!
# Lifting Kummer independence through powers in the presence of roots of unity


## Results and constructions

* `DucciIIIKummer.Independent.pow`
-/

@[expose] public section
namespace DucciIIIKummer

variable {F : Type*} [Field F] {a b ζ : F}

theorem Independent.pow {ℓ k : ℕ} [NeZero ℓ] (h : Independent ℓ a b)
    (hz : IsPrimitiveRoot ζ (ℓ^k)) : Independent (ℓ^k) a b := by
  induction k generalizing ζ with
  | zero => intro i j c _; simp
  | succ k ih =>
    intro i j c hc
    have hc' := hc
    rw [pow_succ, pow_mul] at hc'
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := h _ _ _ hc'
    have hpos := NeZero.pos ℓ
    have hζ := hz.pow (by positivity) (pow_succ ℓ k)
    have hprev := hz.pow (by positivity) (pow_succ' ℓ k)
    let w := a^u * b^v
    have hw : w^ℓ = (c^(ℓ^k))^ℓ := by
      unfold w
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm u, Nat.mul_comm v]
      exact hc'
    have hu : ∃ t : F, w = t^(ℓ^k) := by
      by_cases h0 : c = 0
      · rw [h0, zero_pow (by positivity), zero_pow (by positivity)] at hw
        exact ⟨0, by rw [zero_pow (by positivity)]; exact eq_zero_of_pow_eq_zero hw⟩
      have hh : (w / c^(ℓ^k))^ℓ = 1 := by
        rw [div_pow, hw, div_self (pow_ne_zero _ (pow_ne_zero _ h0))]
      obtain ⟨i,_,hi⟩ := hζ.eq_pow_of_pow_eq_one hh
      refine ⟨ζ^i * c, ?_⟩
      rw [mul_pow, pow_right_comm ζ, hi, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
    obtain ⟨t,ht⟩ := hu
    have hdiv := ih hprev u v t ht
    rw [pow_succ']
    exact ⟨Nat.mul_dvd_mul_left ℓ hdiv.1, Nat.mul_dvd_mul_left ℓ hdiv.2⟩

end DucciIIIKummer
