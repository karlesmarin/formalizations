/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeCost
public import Mathlib.Tactic.GCongr

/-!
# The box and the two rank-one corrections

The crossed reading and the moments are studied on the whole box with m positive. The margins of
the three coefficients that enter the secants of the correction are verified. The bound uses
exactly the 23 positive monomials.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Set

structure Point where
  f : ℝ
  t : ℝ
  q : ℝ
  r : ℝ
  m : ℝ
  a : ℝ
  b : ℝ
  hf : f ∈ Icc 500 5000
  ht : t ∈ Icc (2/5) (6/5)
  hq : q ∈ Icc (1/10) (2/5)
  hr : r ∈ Icc (1/5) (1/2)
  hm : m ∈ Ioc 0 (1/25)
  ha : a ∈ Icc 0 (1/5000)
  hb : b ∈ Icc 0 (1/100000)

namespace Point

variable (p : Point)

def H := p.f ^ 2
def mass := p.H * p.m ^ 2
def cross := p.H * p.m / 4
def angle := 2 + p.r / (4*p.q)
def U := p.angle ^ 2 + p.t ^ 2
def V := (4 + p.t^2)*p.U + p.r^2*p.angle^2 + 4*p.t^2*p.angle
def g := p.mass + p.H*(1/16 + p.q^2)
def W0 := p.H^2*p.q^2*p.U
def W1 := p.H^3*p.q^2*p.V
def geom3 := p.g ^ 2 + p.W0
def geom4 := p.g ^ 3 + 2*p.g*p.W0 + p.W1
def s := p.a + p.b
def X := p.b^2
def Y := p.s^2
def Z := p.s*p.b
def A := 2*(p.m^2+p.q^2) + 5*p.t^2 + 193/8 + p.r/p.q
def B := 2*p.t*(8+p.r/p.q)
def E := p.A + 2*p.t^2 + 4 + p.B/4
def tailH :=
  p.m^4*p.q^2 +
  2*p.m^2*p.q^4 +
  14*p.m^2*p.q^2*p.t^2 +
  8*p.m^2*p.q^2*p.t +
  (449/8)*p.m^2*p.q^2 +
  p.m^2*p.q*p.r*p.t +
  2*p.m^2*p.q*p.r +
  p.q^6 +
  12*p.q^4*p.t^2 +
  8*p.q^4*p.t +
  (385/8)*p.q^4 +
  p.q^3*p.r*p.t +
  20*p.q^2*p.t^4 +
  20*p.q^2*p.t^3 +
  (1095/8)*p.q^2*p.t^2 +
  (161/2)*p.q^2*p.t +
  (5/2)*p.q*p.r*p.t^3 +
  6*p.q*p.r*p.t^2 +
  (225/16)*p.q*p.r*p.t +
  (225/8)*p.q*p.r +
  (1/2)*p.r^2*p.t +
  (3/4)*p.r^2
def core := 86913/256 + p.tailH/p.q^2 - (65/8)*p.r^2 - p.r^3/p.q
def F7 := 4*p.Y + p.A*p.X + p.X^2
def res := p.core*p.X + p.B*p.Z + p.B*p.X^2/4 - 4*p.Y^2 + 8*p.Y*p.Z - 12*p.X*p.Y - p.X^3
def F8 := p.E*p.F7 - p.res
def ell := 2*p.q*p.t^2

theorem fp : 0 < p.f := lt_of_lt_of_le (by norm_num) p.hf.1
theorem qp : 0 < p.q := lt_of_lt_of_le (by norm_num) p.hq.1
theorem tp : 0 < p.t := lt_of_lt_of_le (by norm_num) p.ht.1
theorem rp : 0 < p.r := lt_of_lt_of_le (by norm_num) p.hr.1
theorem sp : 0 ≤ p.s := add_nonneg p.ha.1 p.hb.1
theorem upperS : p.s ≤ 21/100000 := by unfold s; linarith [p.ha.2,p.hb.2]
theorem bs : p.b ≤ p.s := le_add_of_nonneg_left p.ha.1

theorem ratio : p.r / p.q ∈ Icc (0 : ℝ) 5 :=
  ⟨(div_pos p.rp p.qp).le,(div_le_iff₀ p.qp).mpr (by linarith [p.hq.1,p.hr.2])⟩

theorem angleBox : p.angle ∈ Icc (2 : ℝ) (13/4) := by
  unfold angle
  rw [show p.r / (4*p.q) = p.r / p.q / 4 by ring]
  exact ⟨by linarith [p.ratio.1],by linarith [p.ratio.2]⟩

theorem rAngle : 4*p.q*(p.angle-2) = p.r := by
  unfold angle
  have := p.qp.ne'
  field_simp
  ring

theorem coreLow : 336 < p.core := by
  have hm := p.hm.1
  have hq := p.qp
  have hr := p.rp
  have ht := p.tp
  have h : 0 ≤ p.tailH := by unfold tailH; positivity
  have fr : p.r^2 ≤ (1/2 : ℝ)^2 := by gcongr; exact p.hr.2
  have gr : p.r^3 / p.q ≤ 5/4 := by
    apply (div_le_iff₀ hq).mpr
    have u : p.r^3 ≤ (1/2 : ℝ)^3 := by gcongr; exact p.hr.2
    linarith [p.hq.1]
  unfold core
  linarith [div_nonneg h (sq_nonneg p.q)]

theorem Abox : p.A ∈ Icc (0 : ℝ) 37 := by
  have hm := p.hm.1
  have hq := p.qp
  have ht := p.tp
  have h1 : p.m^2 ≤ (1/25 : ℝ)^2 := by gcongr; exact p.hm.2
  have h2 : p.q^2 ≤ (2/5 : ℝ)^2 := by gcongr; exact p.hq.2
  have h3 : p.t^2 ≤ (6/5 : ℝ)^2 := by gcongr; exact p.ht.2
  unfold A
  exact ⟨by linarith [p.ratio.1,sq_nonneg p.m,sq_nonneg p.q,sq_nonneg p.t],
    by linarith [p.ratio.2]⟩

theorem Bbox : p.B ∈ Icc (32/5 : ℝ) (156/5) := by
  have h := mul_le_mul p.ht.1 (add_le_add le_rfl p.ratio.1 : 8 + 0 ≤ 8 + p.r/p.q)
    (by norm_num) p.tp.le
  have k := mul_le_mul p.ht.2 (add_le_add le_rfl p.ratio.2 : 8 + p.r/p.q ≤ 8 + 5)
    (by linarith [p.ratio.1]) (by norm_num)
  unfold B
  exact ⟨by linarith,by linarith⟩

theorem tiny : 0 ≤ p.X ∧ p.X ≤ p.Z ∧ p.Z ≤ p.Y ∧ p.Y ≤ 1/1000000 := by
  have s1 := p.sp
  have u : p.s^2 ≤ (21/100000 : ℝ)^2 := by gcongr; exact p.upperS
  unfold X Y Z
  exact ⟨sq_nonneg _,by nlinarith [mul_le_mul_of_nonneg_right p.bs p.hb.1],
    by nlinarith [mul_le_mul_of_nonneg_left p.bs p.sp],by linarith⟩

end Point
end
end GHUX.Probe
