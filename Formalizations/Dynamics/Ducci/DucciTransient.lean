module

public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Propagation of an eventual return and divisibility by the minimal period


## Results and constructions

* `DucciTransient.eventual_periodic_iterate`
-/

@[expose] public section

namespace DucciTransient

theorem eventual_periodic_iterate
    {α : Type*} (f : α → α) (x : α) (t d : ℕ)
    (hd : 0 < d) (h : f^[t + d] x = f^[t] x) :
    (∀ k : ℕ, f^[t + k + d] x = f^[t + k] x) ∧
      (0 < Function.minimalPeriod f (f^[t] x) ∧
        Function.minimalPeriod f (f^[t] x) ∣ d) := by
  have hperiod : Function.IsPeriodicPt f d (f^[t] x) := by
    change f^[d] (f^[t] x) = f^[t] x
    rw [← Function.iterate_add_apply, Nat.add_comm]
    exact h
  constructor
  · intro k
    have hk := hperiod.apply_iterate k
    change f^[d] (f^[k] (f^[t] x)) = f^[k] (f^[t] x) at hk
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.add_assoc, Nat.add_comm k t, ← Nat.add_assoc] at hk
    rw [← Function.iterate_add_apply, Nat.add_comm] at hk
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hk
  · exact ⟨hperiod.minimalPeriod_pos hd, hperiod.minimalPeriod_dvd⟩

end DucciTransient
