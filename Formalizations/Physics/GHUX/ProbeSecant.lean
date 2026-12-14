/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbePoint

/-!
# Admissible secants of the two breaking parameters

The half-line of allowed secants is verified, even if one insertion vanishes. An exact linear
elimination controls three quadratic entries from two residues and from the variations of the
coefficients.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
namespace Point

theorem cone (p q : Point) (hx : p.X ≤ q.X) : -|q.Y - p.Y| ≤ 2*(q.Z-p.Z) := by
  have hb : p.b ≤ q.b := by
    unfold X at hx
    nlinarith [p.hb.1,q.hb.1]
  have hs := add_nonneg q.sp p.sp
  unfold Y Z
  rw [sq_sub_sq, abs_mul, abs_of_nonneg hs]
  have h₁ := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hb) hs
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (q.s-p.s)) (add_nonneg q.hb.1 p.hb.1)
  have h₃ := mul_le_mul_of_nonneg_right (add_le_add q.bs p.bs) (abs_nonneg (q.s-p.s))
  linarith

def cx (p q : Point) := p.core + p.B*(q.X+p.X)/4 - 12*q.Y -
  (q.X^2+p.X*q.X+p.X^2)
def cy (p q : Point) := -4*(q.Y+p.Y) + 8*q.Z - 12*p.X
def cz (p : Point) := p.B + 8*p.Y
def cf (p q : Point) := p.A + q.X + p.X

theorem margins (p q : Point) :
    300 ≤ p.cx q ∧ |p.cy q| ≤ 1 ∧ 6 ≤ p.cz ∧ p.cz ≤ 32 ∧ |p.cf q| ≤ 40 := by
  obtain ⟨px,pz,py,pu⟩ := p.tiny
  obtain ⟨qx,qz,qy,qu⟩ := q.tiny
  obtain ⟨a,b⟩ := p.Abox
  obtain ⟨c,d⟩ := p.Bbox
  have pos := mul_nonneg (show 0 ≤ p.B by linarith) (add_nonneg qx px)
  have p1 : p.X ≤ 1 := by linarith
  have q1 : q.X ≤ 1 := by linarith
  have g : p.X*q.X ≤ 1*1 := mul_le_mul p1 q1 qx zero_le_one
  have h := mul_le_mul p1 p1 px zero_le_one
  have k := mul_le_mul q1 q1 qx zero_le_one
  unfold cx cy cz cf
  rw [abs_le,abs_le]
  have hH := p.coreLow
  refine ⟨?_,⟨?_,?_⟩,?_,?_,⟨?_,?_⟩⟩ <;> linarith

theorem firstDiff (p q : Point) :
    q.F7 - p.F7 - (q.A-p.A)*q.X = 4*(q.Y-p.Y) + p.cf q*(q.X-p.X) := by
  unfold F7 cf
  ring

theorem secondDiff (p q : Point) :
    q.res - p.res - (q.core-p.core)*q.X - (q.B-p.B)*(q.Z+q.X^2/4) =
    p.cx q*(q.X-p.X) + p.cy q*(q.Y-p.Y) + p.cz*(q.Z-p.Z) := by
  unfold res cx cy cz
  ring

end Point

theorem secantBound {x y z a b c e u v : ℝ} (hx : 0 ≤ x) (hz : -|y| ≤ 2*z)
    (ha : 300 ≤ a) (hb : |b| ≤ 1) (hc : 6 ≤ c) (hd : c ≤ 32) (he : |e| ≤ 40)
    (hu : u = 4*y + e*x) (hv : v = a*x + b*y + c*z) :
    |x| + |y| + |z| ≤ 6*(|u| + |v|) := by
  have ex : |e*x| ≤ 40*x := by
    rw [abs_mul, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right he hx
  have yy : 4*|y| ≤ |u| + 40*x := by
    have := abs_sub u (e*x)
    rw [show u-e*x = 4*y by linarith, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)] at this
    linarith
  have ax := mul_le_mul_of_nonneg_right ha hx
  have by₁ : -|y| ≤ b*y := by
    have by₂ : |b*y| ≤ 1*|y| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    linarith [neg_le_abs (b*y)]
  have cz : 6*|z| - 19*|y| ≤ c*z := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
      linarith [mul_le_mul_of_nonneg_right hc h,abs_nonneg y]
    · rw [abs_of_nonpos h]
      linarith [mul_le_mul_of_nonpos_right hd h]
  rw [abs_of_nonneg hx]
  linarith [le_abs_self v,abs_nonneg u,abs_nonneg v,abs_nonneg z]

namespace Point

def gap (p q : Point) :=
  diff F7 p q + diff A p q + diff res p q + diff core p q + diff B p q

def joint (p q : Point) := diff X p q + diff Y p q + diff Z p q

theorem xBound (p : Point) : |p.X| ≤ 1 ∧ |p.Z+p.X^2/4| ≤ 1 := by
  obtain ⟨h,i,j,k⟩ := p.tiny
  have l : p.X ≤ 1 := by linarith
  rw [abs_le,abs_le]
  have u := mul_le_mul l l h zero_le_one
  exact ⟨⟨by linarith,l⟩,⟨by linarith [sq_nonneg p.X],by linarith⟩⟩

theorem ordered (p q : Point) (hx : p.X ≤ q.X) : joint q p ≤ 6 * gap q p := by
  obtain ⟨a,b,c,d,e⟩ := p.margins q
  have sub (x y z : ℝ) (hz : |z| ≤ 1) : |x - y*z| ≤ |x| + |y| := by
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  have h := secantBound (sub_nonneg.mpr hx) (cone p q hx) a b c d e
    (p.firstDiff q) (p.secondDiff q)
  unfold joint gap diff
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have s := sub (q.F7-p.F7) (q.A-p.A) q.X q.xBound.1
  have t := sub (q.res-p.res) (q.core-p.core) q.X q.xBound.1
  have f := sub (q.res-p.res-(q.core-p.core)*q.X) (q.B-p.B) _ q.xBound.2
  linarith

theorem both (p q : Point) : joint p q ≤ 6 * gap p q := by
  rcases le_total q.X p.X with h|h
  · exact q.ordered p h
  · have sym (f : Point → ℝ) : diff f p q = diff f q p := abs_sub_comm _ _
    unfold joint gap
    simp only [sym]
    exact p.ordered q h

end Point
end
end GHUX.Probe
