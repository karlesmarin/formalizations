module
public import Mathlib.Algebra.Field.ZMod
public import Formalizations.Dynamics.Ducci.DucciStride
public import Formalizations.Dynamics.Ducci.DucciPrimeOrder
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Fourier diagonalization of the shift and Ducci operators over a field with a primitive root


## Results and constructions

* `DucciFourier.inject`
* `DucciFourier.rot`
* `DucciFourier.step`
* `DucciFourier.powers`
* `DucciFourier.rel`
-/

@[expose] public section
noncomputable section
namespace DucciFourier
open Papers.arxiv_2502_03345 DucciFitting DucciStride
theorem inject {F : Type*} [Field F] {n : ℕ} [NeZero n] {z : F}
    (hz : IsPrimitiveRoot z n) (x y : Fin n → F)
    (h : ∀ j : Fin n, ∑ i : Fin n, x i * (z ^ j.val) ^ i.val =
      ∑ i : Fin n, y i * (z ^ j.val) ^ i.val) : x = y := by
  have hi : Function.Injective (fun j : Fin n => z ^ j.val) :=
    fun i j he => Fin.ext (hz.pow_inj i.isLt j.isLt he)
  apply Matrix.mulVec_injective_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hi)
  funext j
  simpa only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using h j

variable {F : Type*} [Field F] {p n : ℕ} [Fact p.Prime] [NeZero n]
variable (f : ZMod p →+* F) {w : F}

def ev (w : F) (x : X p n) := ∑ i : Fin n, f (x i) * w^i.val

theorem rot (hw : w^n = 1) (x : X p n) : ev f w (shift x) = w⁻¹ * ev f w x := by
  have hn := NeZero.pos n
  have hw0 : w ≠ 0 := by intro h; rw [h, zero_pow hn.ne'] at hw; exact zero_ne_one hw
  apply mul_left_cancel₀ hw0
  rw [mul_inv_cancel_left₀ hw0, ev, ev, Finset.mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i : Fin n => f (x i) * w^i.val))
  apply Finset.sum_congr rfl
  intro i _
  have hv : (i+1 : Fin n).val = (i.val+1)%n := by simp [Fin.add_def]
  have hp : w^((i.val+1)%n) = w^(i.val+1) := by
    conv => rhs; rw [← Nat.mod_add_div (i.val+1) n, pow_add, pow_mul, hw, one_pow, mul_one]
  simp only [shift_apply, Equiv.coe_addRight, hv, hp, pow_succ]
  ring

theorem step (hw : w^n = 1) (x : X p n) : ev f w (map x) = (1+w⁻¹)*ev f w x := by
  rw [add_mul, one_mul, ← rot f hw]
  simp only [ev, map_apply_eq_add_shift, _root_.map_add, add_mul, Finset.sum_add_distrib]

theorem powers (hw : w^n = 1) (x : X p n) (a : ℕ) :
    ev f w (map^[a] x) = (1+w⁻¹)^a*ev f w x ∧ ev f w (shift^[a] x) = (w⁻¹)^a*ev f w x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step f hw, rot f hw, ih.1,
      ih.2, pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact ⟨rfl,rfl⟩

include f in
theorem rel {z : F} (hz : IsPrimitiveRoot z n) (hp : Nat.Coprime p n) (a b : ℕ) :
    Rel p n a b ↔ ∀ w : F, w^n = 1 → 1+w ≠ 0 → (1+w)^a = w^b := by
  constructor
  · intro h w hw hw0
    let x : X p n := fun i => if i = 0 then 1 else 0
    have hw' : (w⁻¹)^n = 1 := by rw [inv_pow, hw, inv_one]
    have hx : ev f w⁻¹ x = 1 := by simp [ev, x, apply_ite f]
    have he := congrArg (ev f w⁻¹) (h ⟨_, DucciPrimeOrder.image_mem (NeZero.pos n) hp x⟩)
    change ev f w⁻¹ (map^[a] (map x)) = ev f w⁻¹ (shift^[b] (map x)) at he
    rw [(powers f hw' _ a).1, (powers f hw' _ b).2, step f hw', hx, mul_one, inv_inv] at he
    exact mul_right_cancel₀ hw0 he
  · intro h x
    have he : (fun i => f ((map^[a] x.val) i)) = fun i => f ((shift^[b] x.val) i) := by
      apply inject hz
      intro j
      let v := z^j.val
      have hv : v^n = 1 := by unfold v; rw [pow_right_comm, hz.pow_eq_one, one_pow]
      change ev f v (map^[a] x.val) = ev f v (shift^[b] x.val)
      rw [(powers f hv _ a).1, (powers f hv _ b).2]
      by_cases hh : 1+v⁻¹ = 0
      · obtain ⟨y, rfl⟩ := DucciFitting.bijective.2 x
        change _ * ev f v (map y.val) = _ * ev f v (map y.val)
        rw [step f hv, hh, zero_mul, mul_zero, mul_zero]
      · rw [h v⁻¹ (by rw [inv_pow, hv, inv_one]) hh]
    exact funext fun i => f.injective (congrFun he i)
end DucciFourier
