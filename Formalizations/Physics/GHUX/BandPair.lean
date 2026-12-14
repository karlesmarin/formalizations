/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.BandSign

/-!
# Order of poles and zeros of the two factors

In the ring box and for 0<δ≤10⁻⁴ the two signs σ=±δ are compared. The two simple roots of the
numerators and the order of the poles are obtained, assigning zero to the pole that does not
exist on the positive half-axis. The left branch exists exactly when B(0)+δtW(0)<0. The
development starts from the four scalar minors of the ring.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Band
noncomputable section

variable {t q r σ δ x : ℝ} {v w : Coeff}

def normalized (t q r σ : ℝ) : Coeff := coeff t (r/(2*q)) (1-2*q*r) (2+σ)

theorem normalized_bounds (hb : RingZeros.Box t q r) (hs : |σ| ≤ 1/10000) :
    Bounds t (r/(2*q)) (1-2*q*r) (2+σ) := by
  have hq : 0 < q := by linarith only [hb.qlo]
  have hr : 0 < r := by linarith only [hb.rlo]
  have hqr : q*r ≤ (2/5:ℝ)*(1/2) := by gcongr; exact hb.qhi; exact hb.rhi
  have hi := abs_le.mp hs
  refine ⟨hb.tlo,hb.thi,(le_div_iff₀ (by positivity)).mpr ?_,
    (div_le_iff₀ (by positivity)).mpr ?_,?_,?_,?_,?_⟩
  · linarith only [hb.rlo,hb.qhi]
  · linarith only [hb.qlo,hb.rhi]
  · linarith only [hqr]
  · linarith only [mul_pos hq hr]
  · linarith only [hi.1]
  · linarith only [hi.2]

theorem normalized_regular (hb : RingZeros.Box t q r) (hs : |σ| ≤ 1/10000) :
    Regular t (normalized t q r σ) := regular_coeff (normalized_bounds hb hs)

theorem normalized_A (hq : 0 < q) (t r σ x : ℝ) :
    (2*q)*A (normalized t q r σ) x =
      RingZeros.U t q r x 1 + σ*RingZeros.C t q r x 1 := by
  simp only [A,normalized,coeff,RingZeros.U,RingZeros.C,RingZeros.L,RingZeros.K,RingZeros.P]
  field_simp
  ring

theorem normalized_D (hq : 0 < q) (t r σ x : ℝ) :
    (2*q)*D t (normalized t q r σ) x =
      (2+σ)*(RingZeros.B t q r x 1 + σ*t*RingZeros.W t q r x 1) := by
  simp only [D,A,J,normalized,coeff,RingZeros.B,RingZeros.W,RingZeros.K,RingZeros.P]
  field_simp
  ring

theorem positive_W (hb : RingZeros.Box t q r) (hx : 0 ≤ x) : 0 < RingZeros.W t q r x 1 := by
  have ht : 0 < t := by linarith only [hb.tlo]
  have hq : 0 < q := by linarith only [hb.qlo]
  have hr : 0 < r := by linarith only [hb.rlo]
  unfold RingZeros.W
  positivity

theorem shifted_gap (hb : RingZeros.Box t q r) (hs : |σ| ≤ 1/10000) (hx : 0 ≤ x) :
    RingZeros.C t q r x 1 < RingZeros.B t q r x 1 + σ*t*RingZeros.W t q r x 1 := by
  have ht : 0 < t := by linarith only [hb.tlo]
  have hq : 0 < q := by linarith only [hb.qlo]
  have hr : 0 < r := by linarith only [hb.rlo]
  have hk : 0 < 2+σ := by linarith only [(abs_le.mp hs).1]
  have hz : 0 < 2+σ-t*(1-2*q*r) := by
    linarith only [(abs_le.mp hs).1,hb.thi,show 0 < t*q*r by positivity]
  rw [← sub_pos,show RingZeros.B t q r x 1 + σ*t*RingZeros.W t q r x 1 -
      RingZeros.C t q r x 1 =
      r*t*(2+σ-t*(1-2*q*r))*(x+4+t^2) + 2*q*t^2*((x+t^2)^2+4*x) +
      8*q*t*(2+σ)*(x+4) by
    unfold RingZeros.B RingZeros.C RingZeros.W RingZeros.L RingZeros.K RingZeros.P
    ring]
  positivity

/-- A nonpositive pole is represented by 0. -/
structure Pole (t : ℝ) (v : Coeff) (l : ℝ) : Prop where
  nonneg : 0 ≤ l
  value : 0 ≤ D t v l
  vanishes : 0 < l → D t v l = 0

theorem pole_exists {a : ℝ} (ha : 0 < a)
    (hd : 0 < D t v a) : ∃ l : ℝ, Pole t v l ∧ l < a := by
  by_cases hn : 0 ≤ D t v 0
  · exact ⟨0,⟨le_rfl,hn,fun hu => (lt_irrefl _ hu).elim⟩,ha⟩
  obtain ⟨l,hl,h⟩ := zero_up ha (fun y _ => (derD t v y).continuousAt.continuousWithinAt)
    (not_le.mp hn) hd
  exact ⟨l,⟨hl.1.le,h.ge,fun _ => h⟩,hl.2⟩

theorem D_before (ht : 0 < t) (hv : Regular t v) {l : ℝ} (hp : Pole t v l)
    (hx : 0 ≤ x) (hxl : x < l) : D t v x < 0 :=
  (d_asc ht hv hx hp.nonneg hxl).trans_eq (hp.vanishes (hx.trans_lt hxl))

theorem D_after (ht : 0 < t) (hv : Regular t v) {l : ℝ} (hp : Pole t v l)
    (hxl : l < x) : 0 < D t v x :=
  hp.value.trans_lt (d_asc ht hv hp.nonneg (hp.nonneg.trans hxl.le) hxl)

/-- Pole indices l ≤ m lie strictly before the ordered numerator roots a < b. -/
structure Chart (t : ℝ) (v w : Coeff) where
  l : ℝ
  m : ℝ
  a : ℝ
  b : ℝ
  ht : 0 < t
  left : Regular t v
  right : Regular t w
  pl : Pole t v l
  pm : Pole t w m
  za : A v a = 0
  zb : A w b = 0
  lm : l ≤ m
  ma : m < a
  ab : a < b

theorem a_pos (g : Chart t v w) : 0 < g.a := g.pm.nonneg.trans_lt g.ma
theorem b_pos (g : Chart t v w) : 0 < g.b := (a_pos g).trans g.ab

private theorem pole_order (hb : RingZeros.Box t q r) (hd : 0 < δ)
    (hδ : δ ≤ 1/10000) {l m : ℝ} (hl : Pole t (normalized t q r δ) l)
    (hm : Pole t (normalized t q r (-δ)) m) : l ≤ m := by
  have ht : 0 < t := by linarith only [hb.tlo]
  have hq : 0 < q := by linarith only [hb.qlo]
  have hk : 0 < 2 + -δ := by linarith only [hδ]
  have hv := normalized_regular hb ((abs_of_pos hd).le.trans hδ)
  have hy : 0 ≤ RingZeros.B t q r m 1 + -δ*t*RingZeros.W t q r m 1 := by
    apply nonneg_of_mul_nonneg_right _ hk
    rw [← normalized_D hq]
    exact mul_nonneg (by positivity) hm.value
  by_contra! h
  have hneg := mul_neg_of_pos_of_neg (show 0 < 2*q by positivity)
    (D_before ht hv hl hm.nonneg h)
  rw [normalized_D hq] at hneg
  have hz : 0 < δ*t*RingZeros.W t q r m 1 := mul_pos (mul_pos hd ht) (positive_W hb hm.nonneg)
  exact (not_lt.mpr (mul_nonneg (by positivity : 0 ≤ 2+δ)
    (show 0 ≤ RingZeros.B t q r m 1 + δ*t*RingZeros.W t q r m 1 by linarith only [hy,hz]))) hneg

theorem ring_chart (hb : RingZeros.Box t q r) (hd : 0 < δ) (hδ : δ ≤ 1/10000) :
    Nonempty (Chart t (normalized t q r δ) (normalized t q r (-δ))) := by
  have ht : 0 < t := by linarith only [hb.tlo]
  have hq : 0 < q := by linarith only [hb.qlo]
  have hr : 0 < r := by linarith only [hb.rlo]
  have hv := normalized_regular hb ((abs_of_pos hd).le.trans hδ)
  have hs : |-δ| ≤ 1/10000 := by rw [abs_neg,abs_of_pos hd]; exact hδ
  have hw := normalized_regular hb hs
  obtain ⟨a,ha,za⟩ := root_A hv
  obtain ⟨b,hb',zb⟩ := root_A hw
  have hu := normalized_A hq t r δ a
  rw [za,mul_zero] at hu
  have hc : 0 < RingZeros.C t q r a 1 := by
    have hh : 0 < t*(8*q*a*(a+(4+t^2)*1)+r*RingZeros.P t a 1)*1 := by
      unfold RingZeros.P
      positivity
    apply pos_of_mul_pos_right (a := 2+δ) _ (by positivity)
    unfold RingZeros.U at hu
    linarith only [hu,hh]
  have hn : A (normalized t q r (-δ)) a < 0 := by
    apply neg_of_mul_neg_right _ (show 0 ≤ 2*q by positivity)
    rw [normalized_A hq]
    linarith only [hu,mul_pos hd hc]
  have hab : a < b := by
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · exact (hn.ne (h ▸ zb)).elim
    · exact (hn.not_ge (A_after hw zb hb'.le h).le).elim
  have hvd : 0 < D t (normalized t q r δ) a := by
    rw [D,za,zero_add]
    exact mul_pos ht (j_pos hv ha.le)
  have hwd : 0 < D t (normalized t q r (-δ)) a := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 2*q by positivity)
    rw [normalized_D hq]
    exact mul_pos (by linarith only [hδ]) (hc.trans (shifted_gap hb hs ha.le))
  obtain ⟨l,hl,_⟩ := pole_exists ha hvd
  obtain ⟨m,hm,hma⟩ := pole_exists ha hwd
  exact ⟨⟨l,m,a,b,ht,hv,hw,hl,hm,za,zb,pole_order hb hd hδ hl hm,hma,hab⟩⟩

theorem left_iff (hb : RingZeros.Box t q r) (hd : 0 < δ)
    (g : Chart t (normalized t q r δ) (normalized t q r (-δ))) :
    0 < g.l ↔ RingZeros.B t q r 0 1 + δ*t*RingZeros.W t q r 0 1 < 0 := by
  have hq : 0 < q := by linarith only [hb.qlo]
  have hh : 0 < 2+δ := by positivity
  have neg {a : ℝ} (ha : 0 < a) (b : ℝ) : a*b < 0 ↔ b < 0 :=
    ⟨fun h => neg_of_mul_neg_right h ha.le,mul_neg_of_pos_of_neg ha⟩
  rw [← neg hh,← normalized_D hq,neg (by positivity : 0 < 2*q)]
  exact ⟨D_before g.ht g.left g.pl le_rfl,fun hn => g.pl.nonneg.lt_of_ne (by
    intro he
    exact hn.not_ge (he.symm ▸ g.pl.value))⟩

end
end GHUX.Band
