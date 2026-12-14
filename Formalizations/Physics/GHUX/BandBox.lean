/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.RingZeros
public import Mathlib.Tactic.LinearCombination

/-!
# Inequalities for the coefficients of the ring with two insertions

A is normalized by 2q and J by 2qt. In the enlarged box h=r/(2q), e=1−2qr, k=2+σ, the coefficient
inequalities that control the derivative of the ratio of cubics are obtained. Division by k²−4 is
done polynomially, bounding the quotient and proving the sign of the remainder also at the
endpoints. These bounds are algebraic and do not presuppose a classification of roots.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Band
noncomputable section

/-- A(x) = −a + bx + cx² + kx³ and J(x) = p + lx + sx². -/
structure Coeff where
  a : ℝ
  b : ℝ
  c : ℝ
  k : ℝ
  p : ℝ
  l : ℝ
  s : ℝ

def coeff (t h e k : ℝ) : Coeff where
  a := h*(16*k*e+t^5)
  b := k*((4+t^2)^2-4*t^2-h*e*(8+t^2))-t*(4*(4+t^2)+h*(2*t^2+4))
  c := k*(8+2*t^2-h*e)-t*(4+h)
  k := k
  p := k*((k-t*e)*h*(4+t^2)+t^5+16*k)+h*t^4
  l := k*((k-t*e)*h+t*(2*t^2+4)+4*k)+4*(4+t^2)+h*(2*t^2+4)
  s := k*t+4+h

def c₂ (v : Coeff) := 3*v.a*v.s-v.b*v.l+v.c*v.p
def c₃ (v : Coeff) := 2*(v.k*v.p-v.b*v.s)
def c₄ (v : Coeff) := v.k*v.l-v.c*v.s

structure Bounds (t h e k : ℝ) : Prop where
  tlo : 2/5 ≤ t
  thi : t ≤ 6/5
  hlo : 1/4 ≤ h
  hhi : h ≤ 5/2
  elo : 3/5 ≤ e
  ehi : e ≤ 1
  klo : 19999/10000 ≤ k
  khi : k ≤ 20001/10000

structure Regular (t : ℝ) (v : Coeff) : Prop where
  a : 0 < v.a
  c : 0 < v.c
  k : 0 < v.k
  p : 0 < v.p
  l : 0 < v.l
  s : 0 < v.s
  bl : 0 < v.b + t*v.l
  first : 0 < v.a*v.l + v.b*v.p
  pl : v.p < 2*v.l
  ls : v.l < 10*v.s
  last : 0 < c₄ v
  mid : 8*c₄ v < c₃ v
  early : 4*c₃ v < c₂ v
  cap : c₂ v < 2*v.a*v.l

variable {t h e k : ℝ}

private theorem correct (z : Bounds t h e k) {X : ℝ} (A B R Y : ℝ)
    (hid : X = (k^2-4)*(A-B)+R)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : A ≤ Y) (hb : B ≤ Y)
    (hr : Y/2000 < R) : 0 < X := by
  have hd : |k^2-4| ≤ 1/2000 := by
    rw [abs_le]
    constructor <;> nlinarith only [z.klo,z.khi]
  have he : |A-B| ≤ Y := abs_le.mpr ⟨by linarith only [hA,hb], by linarith only [hB,ha]⟩
  have hx : |(k^2-4)*(A-B)| ≤ 1/2000 * Y := by
    rw [abs_mul]
    exact mul_le_mul hd he (abs_nonneg _) (by norm_num)
  rw [hid]
  linarith only [(abs_le.mp hx).1,hr]

private theorem elementary (z : Bounds t h e k) :
    0 < t ∧ 0 < h ∧ 0 < e ∧ 19/10 ≤ k ∧ k ≤ 21/10 ∧
    0 < k ∧ t ≤ 2 ∧ h ≤ 3 ∧ k ≤ 3 := by
  rcases z with ⟨a,b,c,d,e,f,g,h⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

private theorem slope (z : Bounds t h e k) :
    (1/2+t^2/16)*(coeff t h e k).p < (coeff t h e k).l := by
  obtain ⟨ht,hh,he,hklo,hkhi,hk,ht2,hh3,hk3⟩ := elementary z
  have he1 := z.ehi
  rw [← sub_pos]
  refine correct z (0)
    (h*t^4/16 + 3*h*t^2/4 + h + t^2 + 4)
    (t*(t^4+12*t^2+16)*(h*(e*k-t)+k*(4-t^2))/16) 23 ?_ (by positivity) (by positivity) ?_ ?_ ?_
  · simp only [coeff]
    ring
  · norm_num
  · calc
      _ ≤ (3:ℝ)*(2:ℝ)^4/16 + 3*(3:ℝ)*(2:ℝ)^2/4 + (3:ℝ) + (2:ℝ)^2 + 4 := by gcongr
      _ ≤ _ := by norm_num
  · have hs : -(1/10) ≤ e*k-t := by
      have ha : (3/5:ℝ)*(19/10) ≤ e*k := by gcongr; exact z.elo
      linarith only [ha,z.thi]
    have hi : -(1/4) ≤ h*(e*k-t) := by
      linarith only [mul_le_mul_of_nonneg_left hs hh.le,z.hhi]
    have hq : t^2 ≤ 3/2 := by nlinarith only [ht,z.thi]
    have hk' : (19/10:ℝ) * (5/2) ≤ k*(4-t^2) := by
      gcongr
      linarith only [hq]
    have hsum : 4 ≤ h*(e*k-t)+k*(4-t^2) := by linarith only [hi,hk']
    calc
      _ < (2/5:ℝ)*16*4/16 := by norm_num
      _ ≤ _ := by gcongr; exact z.tlo; nlinarith only [sq_nonneg t, sq_nonneg (t^2)]

private theorem upper_s (z : Bounds t h e k) :
    (coeff t h e k).l < 10*(coeff t h e k).s := by
  obtain ⟨ht,hh,he,hklo,hkhi,hk,ht2,hh3,hk3⟩ := elementary z
  have he1 := z.ehi
  rw [← sub_pos]
  refine correct z (0)
    (h + 4)
    (h*(2+t*(e*k-2*t))+2*t*k*(3-t^2)+(8-4*t^2)) 7 ?_ (by positivity) (by positivity) ?_ ?_ ?_
  · simp only [coeff]
    ring
  · norm_num
  · calc
      _ ≤ (3:ℝ) + 4 := by gcongr
      _ ≤ _ := by norm_num
  · have hq : t^2 ≤ 3/2 := by nlinarith only [ht,z.thi]
    have hu : -(3/2) ≤ e*k-2*t := by
      have ha : (3/5:ℝ)*(19/10) ≤ e*k := by gcongr; exact z.elo
      linarith only [ha,z.thi]
    have hv : 0 ≤ 2+t*(e*k-2*t) := by
      linarith only [mul_le_mul_of_nonneg_left hu ht.le,z.thi]
    have hw : 0 ≤ 3-t^2 := by linarith only [hq]
    linarith only [mul_nonneg hh.le hv, mul_nonneg (by positivity : 0 ≤ 2*t*k) hw,hq]

private theorem last_coeff (z : Bounds t h e k) :
    0 < c₄ (coeff t h e k) := by
  obtain ⟨ht,hh,he,hklo,hkhi,hk,ht2,hh3,hk3⟩ := elementary z
  have he1 := z.ehi
  refine correct z (h*k + 4*k)
    (4*t)
    (h*(e*h*k + 4*e*k + h*t + t^2*k + 8*t)) 21 ?_ (by positivity) (by positivity) ?_ ?_ ?_
  · simp only [c₄, coeff]
    ring
  · calc
      _ ≤ (3:ℝ)*(3:ℝ) + 4*(3:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · calc
      _ ≤ 4*(2:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · calc
      _ < (1/4:ℝ)*(4*(3/5)*(19/10)) := by norm_num
      _ ≤ h*(4*e*k) := by gcongr; exact z.hlo; exact z.elo
      _ ≤ _ := by gcongr; linarith only [show 0 ≤ e*h*k+h*t+t^2*k+8*t by positivity]

private theorem mid_coeff (z : Bounds t h e k) :
    8*c₄ (coeff t h e k) < c₃ (coeff t h e k) := by
  obtain ⟨ht,hh,he,hklo,hkhi,hk,ht2,hh3,hk3⟩ := elementary z
  have he1 := z.ehi
  rw [← sub_pos]
  refine correct z (8*e*h*t + 2*h*t^2*k)
    (8*t^3)
    (2*h*(e*h*t^2*k + 4*e*h*k + 4*e*t^2*k + 16*e*t + 16*e*k + 2*h*t^3 + 2*t^4*k + 12*t^3)) 120 ?_ (by positivity) (by positivity) ?_ ?_ ?_
  · simp only [c₃, c₄, coeff]
    ring
  · calc
      _ ≤ 8*(1:ℝ)*(3:ℝ)*(2:ℝ) + 2*(3:ℝ)*(2:ℝ)^2*(3:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · calc
      _ ≤ 8*(2:ℝ)^3 := by gcongr
      _ ≤ _ := by norm_num
  · calc
      _ < (2:ℝ)*(1/4)*(16*(3/5)*(19/10)) := by norm_num
      _ ≤ 2*h*(16*e*k) := by gcongr; exact z.hlo; exact z.elo
      _ ≤ _ := by
        gcongr
        linarith only [show 0 ≤ e*h*t^2*k+4*e*h*k+4*e*t^2*k+16*e*t+2*h*t^3+2*t^4*k+12*t^3
          by positivity]

private theorem early_coeff (z : Bounds t h e k) :
    4*c₃ (coeff t h e k) < c₂ (coeff t h e k) := by
  obtain ⟨ht,hh,he,hklo,hkhi,hk,ht2,hh3,hk3⟩ := elementary z
  have he1 := z.ehi
  rw [← sub_pos]
  refine correct z (4*e*h^2*k + 8*e*h*t^3 + 4*e*h*t^2*k + 32*e*h*t + 16*e*h*k + h^2*t^3 + h*t^4*k + 8*h*t^3 + 4*h*t^2*k + 16*t^2*k + 64*t)
    (4*e^2*h^2*t + 16*h*k + 4*t^5 + 4*t^4*k + 64*k)
    (2*h*(8*h*(e*(2*k-e*t)-t) + (16*e-8)*t^2*k + 64*(e*(t+k)-t) +
      (6*e*h*t^2*k+2*e*t^4*k+16*e*t^3+3*h*t^5+2*h*t^3+3*t^6*k+12*t^5+16*t^3))) 1652 ?_ (by positivity) (by positivity) ?_ ?_ ?_
  · simp only [c₂, c₃, coeff]
    ring
  · calc
      _ ≤ 4*(1:ℝ)*(3:ℝ)^2*(3:ℝ) + 8*(1:ℝ)*(3:ℝ)*(2:ℝ)^3 + 4*(1:ℝ)*(3:ℝ)*(2:ℝ)^2*(3:ℝ) + 32*(1:ℝ)*(3:ℝ)*(2:ℝ) + 16*(1:ℝ)*(3:ℝ)*(3:ℝ) + (3:ℝ)^2*(2:ℝ)^3 + (3:ℝ)*(2:ℝ)^4*(3:ℝ) + 8*(3:ℝ)*(2:ℝ)^3 + 4*(3:ℝ)*(2:ℝ)^2*(3:ℝ) + 16*(2:ℝ)^2*(3:ℝ) + 64*(2:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · calc
      _ ≤ 4*(1:ℝ)^2*(3:ℝ)^2*(2:ℝ) + 16*(3:ℝ)*(3:ℝ) + 4*(2:ℝ)^5 + 4*(2:ℝ)^4*(3:ℝ) + 64*(3:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · have hf : 0 ≤ e*(2*k-e*t)-t := by
      have ht' : e*t ≤ (1:ℝ)*(6/5) := by gcongr; exact z.thi
      have hg : (3/5:ℝ)*(5/2) ≤ e*(2*k-e*t) := by
        gcongr
        · exact z.elo
        · linarith only [ht',hklo]
      linarith only [hg,z.thi]
    have hl : 0 ≤ 16*e-8 := by linarith only [z.elo]
    have hg : 1/2 ≤ e*(t+k)-t := by
      linarith only [mul_le_mul_of_nonneg_right z.elo (by positivity : 0 ≤ t+k),z.thi,hklo]
    calc
      _ < (2:ℝ)*(1/4)*(64*(1/2)) := by norm_num
      _ ≤ 2*h*(64*(1/2)) := by gcongr; exact z.hlo
      _ ≤ _ := by
        gcongr
        linarith only [hg, show 0 ≤ 8*h*(e*(2*k-e*t)-t) + (16*e-8)*t^2*k +
          (6*e*h*t^2*k+2*e*t^4*k+16*e*t^3+3*h*t^5+2*h*t^3+3*t^6*k+12*t^5+16*t^3)
          by positivity]

private theorem cap_coeff (z : Bounds t h e k) :
    c₂ (coeff t h e k) < 2*(coeff t h e k).a*(coeff t h e k).l := by
  obtain ⟨ht,hh,he,hklo,hkhi,hk,ht2,hh3,hk3⟩ := elementary z
  have he1 := z.ehi
  rw [← sub_pos]
  refine correct z (28*e*h^2*k + 56*e*h*t^3 + 64*e*h*t + 112*e*h*k + 2*h^2*t^5 + 8*h*t^5 + 4*t^5 + 4*t^4*k + 32*t^3 + 64*t)
    (28*e^2*h^2*t + 4*e*h*t^2*k + h^2*t^3 + h*t^4*k + 8*h*t^3 + 12*h*t^2*k + 16*h*k + 16*t^2*k + 64*k)
    (2*h*(h*(e*(80*k-56*e*t-t^6*k)-10*t^3-8*t) +
      (320*e*k-2*e*t^4*k-8*t^4*k-64*t^3-8*t^2*k-64*t) +
      (22*e*h*t^2*k+112*e*t^3+32*e*t^2*k+128*e*t+2*h*t^7+5*h*t^5+
        2*t^8*k+4*t^7+t^6*k+20*t^5))) 5540 ?_ (by positivity) (by positivity) ?_ ?_ ?_
  · simp only [c₂, coeff]
    ring
  · calc
      _ ≤ 28*(1:ℝ)*(3:ℝ)^2*(3:ℝ) + 56*(1:ℝ)*(3:ℝ)*(2:ℝ)^3 + 64*(1:ℝ)*(3:ℝ)*(2:ℝ) + 112*(1:ℝ)*(3:ℝ)*(3:ℝ) + 2*(3:ℝ)^2*(2:ℝ)^5 + 8*(3:ℝ)*(2:ℝ)^5 + 4*(2:ℝ)^5 + 4*(2:ℝ)^4*(3:ℝ) + 32*(2:ℝ)^3 + 64*(2:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · calc
      _ ≤ 28*(1:ℝ)^2*(3:ℝ)^2*(2:ℝ) + 4*(1:ℝ)*(3:ℝ)*(2:ℝ)^2*(3:ℝ) + (3:ℝ)^2*(2:ℝ)^3 + (3:ℝ)*(2:ℝ)^4*(3:ℝ) + 8*(3:ℝ)*(2:ℝ)^3 + 12*(3:ℝ)*(2:ℝ)^2*(3:ℝ) + 16*(3:ℝ)*(3:ℝ) + 16*(2:ℝ)^2*(3:ℝ) + 64*(3:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · have ha : 56*e*t+t^6*k ≤ 56*(1:ℝ)*(6/5)+(6/5)^6*(21/10) := by
      gcongr <;> exact z.thi
    have hb : 10*t^3+8*t ≤ 10*(6/5:ℝ)^3+8*(6/5) := by gcongr <;> exact z.thi
    have hd : (3/5:ℝ)*70 ≤ e*(80*k-56*e*t-t^6*k) := by
      gcongr
      · exact z.elo
      · linarith only [ha,hklo]
    have hf : 0 ≤ e*(80*k-56*e*t-t^6*k)-10*t^3-8*t := by linarith only [hd,hb]
    have hm : 2*e*t^4*k+8*t^4*k+64*t^3+8*t^2*k+64*t ≤
        2*(1:ℝ)*(6/5)^4*(21/10)+8*(6/5)^4*(21/10)+64*(6/5)^3+8*(6/5)^2*(21/10)+64*(6/5) := by
      gcongr <;> exact z.thi
    have hn : (320:ℝ)*(3/5)*(19/10) ≤ 320*e*k := by gcongr; exact z.elo
    calc
      _ < (2:ℝ)*(1/4)*10 := by norm_num
      _ ≤ 2*h*10 := by gcongr; exact z.hlo
      _ ≤ _ := by
        gcongr
        linarith only [hm, hn, show 0 ≤ h*(e*(80*k-56*e*t-t^6*k)-10*t^3-8*t) +
          (22*e*h*t^2*k+112*e*t^3+32*e*t^2*k+128*e*t+2*h*t^7+5*h*t^5+
            2*t^8*k+4*t^7+t^6*k+20*t^5) by positivity]

private theorem linear_base (z : Bounds t h e k) :
    0 < (coeff t h e k).b + (1/2+t^2/16)*(coeff t h e k).a := by
  obtain ⟨ht,hh,he,_,_,hk,_,_,_⟩ := elementary z
  have ht2 : t^2 ≤ 36/25 := by nlinarith only [ht,z.thi]
  have ht4 : t^4 ≤ 9/4 := by nlinarith only [ht2,sq_nonneg t]
  have hk' : -(1/10000 : ℝ)*(16 + 4*(36/25) + 9/4) ≤
      (k-2)*(16 + 4*t^2 + t^4) := by
    have hg : -(1/10000) ≤ k-2 := by linarith only [z.klo]
    linarith only [mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 16+4*t^2+t^4),ht2,ht4]
  have hn : h*t*(2*t^2+4) ≤ (5/2:ℝ)*(6/5)*(2*(36/25)+4) := by
    gcongr
    · exact z.hhi
    · exact z.thi
  have hh' : 0 ≤ (1/2+t^2/16)*h*t^5 := by positivity
  simp only [coeff]
  linarith only [hk',hn,hh',sq_nonneg (t-1),ht2,sq_nonneg (t*(t-1))]

private theorem linear_shifted (z : Bounds t h e k) :
    0 < (coeff t h e k).b + t*(coeff t h e k).l := by
  obtain ⟨ht,hh,he,hklo,hkhi,hk,_,_,_⟩ := elementary z
  have htk : (2/5:ℝ)*(19/10) ≤ t*k := by gcongr; exact z.tlo
  have huv : t*k ≤ (6/5:ℝ)*(21/10) := by gcongr; exact z.thi
  have hr : h*(e*(8+2*t^2)-t*k) ≤ (5/2)*(8+2*t^2-t*k) := by
    have ha := mul_le_mul_of_nonneg_right z.ehi (by positivity : 0 ≤ 8+2*t^2)
    have hb : 0 ≤ 8+2*t^2-t*k := by linarith only [huv,sq_nonneg t]
    exact (mul_le_mul_of_nonneg_left (show e*(8+2*t^2)-t*k ≤ 8+2*t^2-t*k by linarith only [ha]) hh.le).trans
      (mul_le_mul_of_nonneg_right z.hhi hb)
  have heq : (coeff t h e k).b + t*(coeff t h e k).l =
      k * (16+8*t^2+3*t^4+4*t*k-h*(e*(8+2*t^2)-t*k)) := by
    simp only [coeff]
    ring
  rw [heq]
  exact mul_pos hk (by linarith only [hr,htk,sq_nonneg t,sq_nonneg (t^2)])

/-- Coefficient control is uniform on the full product box. -/
theorem regular_coeff (z : Bounds t h e k) : Regular t (coeff t h e k) := by
  obtain ⟨ht,hh,he,hklo,_,hk,_,_,_⟩ := elementary z
  have he' : t*e ≤ (6/5:ℝ)*1 := by gcongr; exact z.thi; exact z.ehi
  have hv : 0 < k-t*e := by linarith only [he',hklo]
  have ha : 0 < (coeff t h e k).a := by simp only [coeff]; positivity
  have hp : 0 < (coeff t h e k).p := by simp only [coeff]; positivity
  refine ⟨ha,?_,hk,hp,?_,?_,linear_shifted z,?_,?_,upper_s z,last_coeff z,
    mid_coeff z,early_coeff z,cap_coeff z⟩
  · have hh' : h*e ≤ (5/2:ℝ)*1 := by gcongr; exact z.hhi; exact z.ehi
    have hm : t*(4+h) ≤ (6/5:ℝ)*(4+5/2) := by gcongr; exact z.thi; exact z.hhi
    have hl : (19/10:ℝ)*(11/2) ≤ k*(8+2*t^2-h*e) := by
      gcongr
      linarith only [hh',sq_nonneg t]
    simp only [coeff]
    linarith only [hm,hl]
  · simp only [coeff]; positivity
  · simp only [coeff]; positivity
  · linarith only [mul_lt_mul_of_pos_left (slope z) ha,
      mul_pos (linear_base z) hp]
  · linarith only [slope z, mul_nonneg (sq_nonneg t) hp.le]

end
end GHUX.Band
