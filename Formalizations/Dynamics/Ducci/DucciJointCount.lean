module

public import Mathlib.GroupTheory.Index

/-!
# Counting two simultaneous additive constraints by a product homomorphism


## Results and constructions

* `DucciJointCount.joint_constraint_card`
-/

@[expose] public section
namespace DucciJointCount

/-- Kernel and image count for two simultaneous additive constraints. -/
theorem joint_constraint_card
    {G A B : Type*} [AddGroup G] [AddGroup A] [AddGroup B]
    (f : G →+ A) (g : G →+ B) :
    Nat.card (f.prod g).ker * Nat.card (f.prod g).range = Nat.card G := by
  exact AddSubgroup.card_ker_mul_card_range (f.prod g)

end DucciJointCount
