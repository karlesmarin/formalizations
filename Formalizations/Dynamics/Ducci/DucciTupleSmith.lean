module
public import Formalizations.Dynamics.Ducci.DucciJointTheorem
public import Formalizations.Dynamics.Ducci.FormalPapers.Defs

/-!
# Matrix and tuple formulations of the return relation and their counts


## Results and constructions

* `DucciTupleSmith.shift_action`
* `DucciTupleSmith.ducci_action`
* `DucciTupleSmith.power_action`
* `DucciTupleSmith.relation_iff`
* `DucciTupleSmith.tuple_count`
* `DucciTupleSmith.kernel_count`
* `DucciTupleSmith.integer_shift_count`
* `DucciTupleSmith.periodic_return`
-/

@[expose] public section
namespace DucciTupleSmith
open Papers.arxiv_2502_03345 DucciJointTheorem
open scoped Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def H (n : ℕ) : Mat n :=
  fun i j => if (⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ : Fin n) = j then 1 else 0
def D (n : ℕ) : Mat n := 1 + H n

variable {m n : ℕ}

def red (m : ℕ) : Mat n →+* Matrix (Fin n) (Fin n) (ZMod m) :=
  (Int.castRingHom (ZMod m)).mapMatrix

theorem shift_action (x : Fin n → ZMod m) : red m (H n) *ᵥ x = shift x := by
  funext i
  change (∑ j, ((H n i j : ℤ) : ZMod m) * x j) = _
  simp [H, shift_apply_mk, ite_mul]

theorem ducci_action (x : Fin n → ZMod m) : red m (D n) *ᵥ x = map x := by
  rw [D, _root_.map_add, map_one, Matrix.add_mulVec, Matrix.one_mulVec, shift_action]
  rfl

theorem power_action (A : Mat n) (f : (Fin n → ZMod m) → (Fin n → ZMod m))
    (hf : ∀ x, red m A *ᵥ x = f x) (t : ℕ) (x : Fin n → ZMod m) :
    red m (A ^ t) *ᵥ x = f^[t] x := by
  induction t with
  | zero => rw [pow_zero, map_one, Matrix.one_mulVec]; rfl
  | succ t ih =>
    rw [pow_succ', map_mul, ← Matrix.mulVec_mulVec, hf, ih, Function.iterate_succ_apply']

theorem relation_iff (e b : ℕ) (x : Fin n → ZMod m) :
    x ∈ (relationHom m (D n) (H n) e b).ker ↔ map^[e] x = shift^[b] x := by
  change red m (D n ^ e - H n ^ b) *ᵥ x = 0 ↔ _
  rw [_root_.map_sub, Matrix.sub_mulVec, power_action _ map ducci_action,
    power_action _ shift shift_action, sub_eq_zero]

theorem tuple_count (hm : 0 < m) (e b : ℕ) (s : Fin n → ℤ)
    (U V : (Mat n)ˣ)
    (h : U.val * (D n ^ e - H n ^ b) * V.val = Matrix.diagonal s) :
    Nat.card {x : Fin n → ZMod m // map^[e] x = shift^[b] x} =
      ∏ i, Nat.gcd m (s i).natAbs := by
  rw [← joint hm (D n) (H n) e b s U V h]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (relation_iff e b x).symm)

theorem kernel_count (hm : 0 < m) (t : ℕ) (s : Fin n → ℤ)
    (U V : (Mat n)ˣ) (h : U.val * D n ^ t * V.val = Matrix.diagonal s) :
    Nat.card {x : Fin n → ZMod m // map^[t] x = 0} =
      ∏ i, Nat.gcd m (s i).natAbs := by
  have hs : U.val * (D n ^ t - (0 : Mat n) ^ 1) * V.val = Matrix.diagonal s := by
    simpa using h
  rw [← joint hm (D n) 0 t 1 s U V hs]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  change map^[t] x = 0 ↔ red m (D n ^ t - (0 : Mat n) ^ 1) *ᵥ x = 0
  rw [pow_one, sub_zero, power_action _ map ducci_action]

theorem integer_shift_count (hm : 0 < m) (hn : 0 < n) (e : ℕ) (b : ℤ)
    (s : Fin n → ℤ) (U V : (Mat n)ˣ)
    (h : U.val * (D n ^ e - H n ^ (b % (n : ℤ)).toNat) * V.val = Matrix.diagonal s) :
    Nat.card {x : Fin n → ZMod m // map^[e] x = shiftZPow b x} =
      ∏ i, Nat.gcd m (s i).natAbs := by
  simp_rw [shiftZPow_eq_iterate_mod hn]
  exact tuple_count hm _ _ s U V h

theorem periodic_return {e : ℕ} {b : ℤ} (x : Fin n → ZMod m)
    (hx : map^[e] x = shiftZPow b x) : map^[e * n] x = x := by
  have h : ∀ k : ℕ, map^[e * k] x = shiftZPow ((k : ℤ) * b) x := by
    intro k
    induction k with
    | zero => simp [shiftZPow_zero]
    | succ k ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hx, map_iterate_shiftZPow, ih,
        ← shiftZPow_add, Nat.cast_succ, add_mul, one_mul, add_comm b]
  rw [h, mul_comm (n : ℤ), ← zero_add (b * (n : ℤ)), shiftZPow_add_mul_n, shiftZPow_zero]

end DucciTupleSmith
