/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldMatch
public import Mathlib.Tactic.LinearCombination

/-!
# Secant in the ring geometry

Rescales the three polynomials of the prefix. Imposes two invariants by construction and gives a
divided difference without a pole for the next one.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold.Sec
noncomputable section

def Q (d : ℝ) := 1+d
def R (d s : ℝ) := 1+s*d
def A (d s : ℝ) := 4*Q d + R d s
def h (d : ℝ) := (2+d)/5
def H (d : ℝ) := 1+d*h d
def Z (q r v : ℝ) := (4*q+r)^2 + 4*q^2*v
def T (v : ℝ) := 64+16*v
def B (q r v : ℝ) :=
  T v * Z q r v + (r*(4*q+r))^2 + 128*q*(4*q+r)*v
def J (q r v : ℝ) := (T v + r^2)*(4*q+r)+64*q*v
def K (q r v : ℝ) := 32*(4*q+r)+2*q*T v
def C (q r v : ℝ) :=
  J q r v ^ 2 + v * K q r v ^ 2 + 4096*(q*v)^2+1024*v*(4*q+r)^2

theorem scale₀ (q r v : ℝ) : Z q r v = 256 * W₀ (q/8) (r/4) v := by
  unfold Z W₀
  ring

theorem scale₁ (q r v : ℝ) : B q r v = 4096 * W₁ (q/8) (r/4) v := by
  unfold B T Z W₁ W₀
  ring

theorem scale₂ (q r v : ℝ) : C q r v = 65536 * W₂ (q/8) (r/4) v := by
  unfold C J K T W₂
  ring

def X (d s : ℝ) := (25*h d*(1+H d)-(4+s)*(A d s+5))/(4*Q d^2)
def Y (d : ℝ) := (h d*(1+H d)-(2+d))/Q d^2
def Δ (d s u : ℝ) := X d s + Y d*u
def V (d s u : ℝ) := u + d*Δ d s u

theorem q_scale (d : ℝ) : 1/16+(Q d/8)^2=H d*(1/16+(1/8)^2) := by
  unfold H h Q
  ring

theorem match₀ (d s u : ℝ) (hq : Q d ≠ 0) :
    Z (Q d) (R d s) (V d s u) = H d ^ 2 * Z 1 1 u := by
  unfold Z V Δ X Y
  field_simp
  unfold A Q R H h
  ring

def F (d s u : ℝ) :=
  (25+4*u)*H d^2*(16*Δ d s u-T u*h d) +
  ((s*A d s+4+s)*(R d s*A d s+5)-25*h d*(H d^2+H d+1)) +
  128*(Q d*A d s*Δ d s u+u*(A d s+4+s-5*h d*(H d^2+H d+1)))

private theorem fdiff (d q a r k v w s u : ℝ)
    (hra : r*a-5=d*(s*a+4+s)) (hqa : q*a-5=d*(a+4+s))
    (hv : v=u+d*w) :
    T v*((1+d*k)^2*(5^2+4*1^2*u)) + (r*a)^2 + 128*q*a*v -
      (1+d*k)^3*(T u*(5^2+4*1^2*u)+(1*5)^2+128*1*5*u) =
    d*((25+4*u)*(1+d*k)^2*(16*w-T u*k) +
        ((s*a+4+s)*(r*a+5)-25*k*((1+d*k)^2+(1+d*k)+1)) +
        128*(q*a*w+u*(a+4+s-5*k*((1+d*k)^2+(1+d*k)+1)))) := by
  unfold T
  rw [hv]
  linear_combination (r*a+5)*hra + 128*u*hqa

theorem Bdiff (d s u : ℝ) (hq : Q d ≠ 0) :
    B (Q d) (R d s) (V d s u) - H d^3*B 1 1 u = d*F d s u := by
  unfold B
  rw [match₀ d s u hq]
  have z : Z 1 1 u = 5^2+4*1^2*u := by unfold Z; ring
  rw [z,show (4:ℝ)*1+1 = 5 by norm_num]
  exact fdiff d (Q d) (A d s) (R d s) (h d) (V d s u) (Δ d s u) s u
    (by unfold A R Q; ring) (by unfold A Q R; ring) rfl

theorem match₁ (d s u : ℝ) (hq : Q d ≠ 0) (hf : F d s u = 0) :
    B (Q d) (R d s) (V d s u) = H d^3*B 1 1 u := by
  apply sub_eq_zero.mp
  rw [Bdiff _ _ _ hq, hf, mul_zero]

end
end GHUX.Fold.Sec
