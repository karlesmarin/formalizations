module
public import Formalizations.Dynamics.Ducci.DucciSixWitness
public import Formalizations.Dynamics.Ducci.DucciSigns
public import Formalizations.Dynamics.Ducci.DucciThreeValuation

/-!
# Local tests for even-time shifts at length six


## Results and constructions

* `DucciSixLocal.scalar`
* `DucciSixLocal.bin`
* `DucciSixLocal.tern`
-/

@[expose] public section
noncomputable section
namespace DucciSixLocal
open Papers.arxiv_2502_03345 DucciFitting DucciAnnihilator DucciSixStable DucciSixWitness
open DucciWPowers DucciStride

variable {m : ℕ}

theorem scalar (x : X m 6) (a : ℤ) :
    action m 6 (a : R m 6) x = (a : ZMod m) • x := by
  rw [map_intCast, Int.cast_smul_eq_zsmul]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem bin (x : X m 6) (hx : DucciSixWitness.S x = 0) (e δ : ℕ) :
    map^[2*e] x = shift^[3*δ+e] x ↔
      ((twoCoeffs e).1 : ZMod m) • x + ((twoCoeffs e).2 : ZMod m) • shift^[3] x =
        shift^[3*δ] x := by
  have fac : 1 + xbar x ^ 2 + xbar x ^ 4 = 0 := by
    unfold xbar
    let f := Ideal.Quotient.mk (ann x)
    change 1 + f _ ^ 2 + f _ ^ 4 = 0
    rw [← map_one f, ← map_pow, ← map_pow, ← _root_.map_add, ← _root_.map_add,
      ← _root_.map_zero f, quotient_eq, _root_.map_add, _root_.map_add, map_one,
      map_pow, map_pow, action_gen, _root_.map_zero, LinearMap.add_apply,
      LinearMap.add_apply, pow_eval, pow_eval]
    exact hx
  have hw : W x = 2 - xbar x ^ 3 := by
    rw [W_eq]
    linear_combination xbar x * fac
  have hu : xbar x ^ 3 * xbar x ^ 3 = 1 := by rw [← pow_add]; exact order_six _
  erw [time_iff, hw, DucciWPowers.two_power (xbar x ^ 3) hu e]
  let f := Ideal.Quotient.mk (ann x)
  have hc (z : ℤ) : (z : R m 6 ⧸ ann x) = f z := by rfl
  erw [hc, hc]
  unfold xbar
  erw [← map_pow f, ← map_pow f, ← map_mul f, ← _root_.map_add f, quotient_eq,
    _root_.map_add, map_mul, map_pow, map_pow, action_gen, LinearMap.add_apply,
    Module.End.mul_apply, scalar, scalar, pow_eval, pow_eval]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem tern {l : ℕ} (v : cycleSubgroup (3 ^ l) 6) (e δ : ℕ) :
    map^[2*e] v.val = shift^[3*δ+e] v.val ↔
      (threeCoeff e : ZMod (3^l)) • (v.val + shift v.val + shift^[2] v.val) = 0 := by
  erw [time_iff, power_three, pow_mul, three_factor, @one_pow (R (3^l) 6 ⧸ ann v.val) _ δ, add_eq_left]
  let f := Ideal.Quotient.mk (ann v.val)
  have hc (z : ℤ) : (z : R (3^l) 6 ⧸ ann v.val) = f z := by rfl
  erw [hc]
  unfold xbar
  erw [← map_one f, ← map_pow f, ← _root_.map_add f,
    ← map_mul f, ← _root_.map_zero f, quotient_eq, map_mul, Module.End.mul_apply,
    scalar, _root_.map_add, _root_.map_add, map_one, map_pow, action_gen, _root_.map_zero,
    LinearMap.add_apply, LinearMap.add_apply, pow_eval]
  rfl

end DucciSixLocal
