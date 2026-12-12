module
public import Formalizations.Dynamics.Ducci.DucciOddOrder
public import Formalizations.Dynamics.Ducci.DucciEvenOrder
public import Formalizations.Dynamics.Ducci.DucciReversal
public import Formalizations.Dynamics.Ducci.DucciStride

/-!
# First Ducci returns for odd and even shift orders on periodic tuples


## Results and constructions

* `DucciReturn.rel_iff`
* `DucciReturn.odd`
* `DucciReturn.even`
-/

@[expose] public section
noncomputable section
namespace DucciReturn
open DucciReversal DucciStride
open scoped Classical

variable (m n : ℕ) [NeZero m] [NeZero n]

omit [NeZero n] in
theorem rel_iff (a b : ℕ) : Rel m n a b ↔ D m n ^ a = H m n ^ b := by
  constructor
  · intro h
    ext x : 1
    apply Subtype.ext
    rw [D_pow, H_pow]
    exact h x
  · intro h x
    rw [← D_pow, ← H_pow, h]

def First (a b : ℕ) : Prop :=
  Rel m n a b ∧ 0 < a ∧ ∀ t j : ℕ, 0 < t → Rel m n t j → a ≤ t

theorem odd (ho : Odd (orderOf (H m n))) :
    let w := orderOf (D m n ^ 2 * (H m n)⁻¹)
    let a := w * Nat.gcd (orderOf (D m n)) 2
    First m n a (((orderOf (H m n) + 1) / 2) * a) := by
  unfold First
  simp only [rel_iff]
  exact DucciOddOrder.first _ _ commute constraint ho

theorem even (he : Even (orderOf (H m n))) :
    let W := D m n ^ 2 * (H m n)⁻¹
    let w := orderOf W
    let h := orderOf (H m n)
    let C := Even w ∧ W ^ (w / 2) = H m n ^ (h / 2)
    First m n (if C then w else 2*w) (if C then (w+h)/2 else w) := by
  have hh := DucciEvenOrder.first _ _ commute constraint he
  simp only [First, rel_iff]
  dsimp only at hh
  split_ifs at hh ⊢ <;> exact hh

end DucciReturn
