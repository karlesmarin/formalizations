/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.BandBox
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Signs and derivatives of the ratio of cubics

For the regular coefficients of the box, the signs of A′J−AJ′, of P=x(A′J−AJ′)−AJ and of
PJ−x(P′J−2PJ′) are proved. An exact identity reduces the logarithmic derivative in the region A>0
to these three signs. Neither simple roots nor a prior bound on the number of zeros is assumed.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Band
noncomputable section

def A (v : Coeff) (x : ℝ) := -v.a + v.b*x + v.c*x^2 + v.k*x^3
def J (v : Coeff) (x : ℝ) := v.p + v.l*x + v.s*x^2
def D (t : ℝ) (v : Coeff) (x : ℝ) := A v x + t * J v x
def A₁ (v : Coeff) (x : ℝ) := v.b + 2*v.c*x + 3*v.k*x^2
def J₁ (v : Coeff) (x : ℝ) := v.l + 2*v.s*x
def D₁ (t : ℝ) (v : Coeff) (x : ℝ) := A₁ v x + t * J₁ v x
def D₂ (t : ℝ) (v : Coeff) (x : ℝ) := 2*v.c + 6*v.k*x + t * (2*v.s)
def U (v : Coeff) (x : ℝ) := A₁ v x * J v x - A v x * J₁ v x
def P (v : Coeff) (x : ℝ) :=
  v.a*v.p + 2*v.a*v.l*x + c₂ v*x^2 + c₃ v*x^3 + c₄ v*x^4
def P₁ (v : Coeff) (x : ℝ) :=
  2*v.a*v.l + 2*c₂ v*x + 3*c₃ v*x^2 + 4*c₄ v*x^3
def V (v : Coeff) (x : ℝ) :=
  P v x*J v x - x*(P₁ v x*J v x-2*P v x*J₁ v x)

variable {v : Coeff} {t x : ℝ}

theorem j_pos (hv : Regular t v) (hx : 0 ≤ x) : 0 < J v x := by
  have hp := hv.p
  have hl := hv.l
  have hs := hv.s
  unfold J
  positivity

theorem j₁_pos (hv : Regular t v) (hx : 0 ≤ x) : 0 < J₁ v x := by
  have hl := hv.l
  have hs := hv.s
  unfold J₁
  positivity

theorem d₁_pos (ht : 0 < t) (hv : Regular t v) (hx : 0 ≤ x) : 0 < D₁ t v x := by
  have hc := hv.c
  have hk := hv.k
  have hs := hv.s
  have hb := hv.bl
  rw [show D₁ t v x = (v.b + t*v.l) + (2*v.c*x + 3*v.k*x^2 + 2*t*v.s*x) by
    unfold D₁ A₁ J₁; ring]
  positivity

theorem d₂_pos (ht : 0 < t) (hv : Regular t v) (hx : 0 ≤ x) : 0 < D₂ t v x := by
  have hc := hv.c
  have hk := hv.k
  have hs := hv.s
  unfold D₂
  positivity

private theorem positive_coeffs (hv : Regular t v) : 0 < c₂ v ∧ 0 < c₃ v ∧ 0 < c₄ v := by
  have hm := hv.mid
  have hl := hv.last
  exact ⟨by linarith only [hm,hl,hv.early],by linarith only [hm,hl],hl⟩

theorem u_pos (hv : Regular t v) (hx : 0 ≤ x) : 0 < U v x := by
  obtain ⟨_,h₃,_⟩ := positive_coeffs hv
  have h₀ := hv.first
  have ha := hv.a
  have hc := hv.c
  have hk := hv.k
  have hp := hv.p
  have hl := hv.l
  have hs := hv.s
  rw [show U v x =
      (v.a*v.l + v.b*v.p) + 2*(v.a*v.s+v.c*v.p)*x +
      (c₃ v/2+v.c*v.l+2*v.k*v.p)*x^2 + 2*v.k*v.l*x^3 + v.k*v.s*x^4 by
    unfold U A J A₁ J₁ c₃; ring]
  positivity

theorem p_eq (v : Coeff) (x : ℝ) : P v x = x*U v x - A v x*J v x := by
  unfold P U A J A₁ J₁ c₂ c₃ c₄
  ring

theorem p_pos (hv : Regular t v) (hx : 0 ≤ x) : 0 < P v x := by
  obtain ⟨h₂,h₃,h₄⟩ := positive_coeffs hv
  have ha := hv.a
  have hp := hv.p
  have hl := hv.l
  unfold P
  positivity

theorem v_pos (hv : Regular t v) (hx : 0 ≤ x) : 0 < V v x := by
  obtain ⟨h₂,h₃,h₄⟩ := positive_coeffs hv
  have ha := hv.a
  have hp := hv.p
  have hl := hv.l
  have hs := hv.s
  have hp' : v.p < 20*v.s := by linarith only [hv.pl,hv.ls]
  have hu : 0 < 4*v.a*v.l^2-c₂ v*v.p := by
    linarith only [mul_lt_mul_of_pos_right hv.cap hp,
      mul_lt_mul_of_pos_left hv.pl (show 0 < 2*v.a*v.l by positivity)]
  have hw : 0 < c₂ v*v.l-2*c₃ v*v.p := by
    linarith only [mul_lt_mul_of_pos_right hv.early hl,
      mul_lt_mul_of_pos_left hv.pl h₃]
  have hy : 0 < c₂ v*v.s-c₄ v*v.p := by
    linarith only [mul_lt_mul_of_pos_right hv.early hs, mul_lt_mul_of_pos_right hv.mid hs,
      mul_lt_mul_of_pos_left hp' h₄, mul_pos h₄ hs]
  have hz : 0 < 2*c₃ v*v.s-c₄ v*v.l := by
    linarith only [mul_lt_mul_of_pos_right hv.mid hs, mul_lt_mul_of_pos_left hv.ls h₄,
      mul_pos h₄ hs]
  rw [show V v x =
      v.a*v.p^2 + 3*v.a*v.p*v.l*x +
      (5*v.a*v.p*v.s + (4*v.a*v.l^2-c₂ v*v.p))*x^2 +
      (8*v.a*v.s*v.l + (c₂ v*v.l-2*c₃ v*v.p))*x^3 +
      3*(c₂ v*v.s-c₄ v*v.p)*x^4 + (2*c₃ v*v.s-c₄ v*v.l)*x^5 + c₄ v*v.s*x^6 by
    unfold V P J J₁ P₁; ring]
  positivity

theorem wronskian (v : Coeff) (x : ℝ) :
    x*(P v x*(A₁ v x*J v x + A v x*J₁ v x) - P₁ v x*(A v x*J v x)) =
      P v x ^ 2 + A v x*V v x := by
  unfold V
  rw [p_eq]
  unfold U
  ring

theorem derA (v : Coeff) (x : ℝ) : HasDerivAt (A v) (A₁ v x) x := by
  have h := ((((hasDerivAt_const x (-v.a))).add ((hasDerivAt_id' x).const_mul (v.b))).add (((hasDerivAt_id' x).pow 2).const_mul (v.c))).add (((hasDerivAt_id' x).pow 3).const_mul (v.k))
  convert h using 1
  · rfl
  · simp only [A₁,Nat.cast_ofNat]; ring

theorem derJ (v : Coeff) (x : ℝ) : HasDerivAt (J v) (J₁ v x) x := by
  have h := (((hasDerivAt_const x (v.p))).add ((hasDerivAt_id' x).const_mul (v.l))).add (((hasDerivAt_id' x).pow 2).const_mul (v.s))
  convert h using 1
  · rfl
  · simp only [J₁,Nat.cast_ofNat]; ring

theorem derP (v : Coeff) (x : ℝ) : HasDerivAt (P v) (P₁ v x) x := by
  have h := (((((hasDerivAt_const x (v.a*v.p))).add ((hasDerivAt_id' x).const_mul (2*v.a*v.l))).add (((hasDerivAt_id' x).pow 2).const_mul (c₂ v))).add (((hasDerivAt_id' x).pow 3).const_mul (c₃ v))).add (((hasDerivAt_id' x).pow 4).const_mul (c₄ v))
  convert h using 1
  · rfl
  · simp only [P₁,Nat.cast_ofNat]; ring

theorem derD (t : ℝ) (v : Coeff) (x : ℝ) : HasDerivAt (D t v) (D₁ t v x) x :=
  (derA v x).add ((derJ v x).const_mul t)

theorem derA₁ (v : Coeff) (x : ℝ) : HasDerivAt (A₁ v) (2*v.c + 6*v.k*x) x := by
  have hd := ((hasDerivAt_const x v.b).add ((hasDerivAt_id' x).const_mul (2*v.c))).add
    (((hasDerivAt_id' x).pow 2).const_mul (3*v.k))
  convert hd using 1
  · rfl
  · simp only [Nat.cast_ofNat]; ring

theorem derJ₁ (v : Coeff) (x : ℝ) : HasDerivAt (J₁ v) (2*v.s) x := by
  have hd := (hasDerivAt_const x v.l).add ((hasDerivAt_id' x).const_mul (2*v.s))
  convert hd using 1
  · rfl
  · ring

theorem derU (v : Coeff) (x : ℝ) :
    HasDerivAt (U v) ((2*v.c+6*v.k*x)*J v x-A v x*(2*v.s)) x := by
  have hd := ((derA₁ v x).mul (derJ v x)).sub ((derA v x).mul (derJ₁ v x))
  convert hd using 1
  · rfl
  · ring

def R (t : ℝ) (v : Coeff) (x : ℝ) := A v x / D t v x
def R₁ (t : ℝ) (v : Coeff) (x : ℝ) := t * U v x / D t v x ^ 2
def Ψ (v : Coeff) (x : ℝ) := 1 + P v x / (A v x * J v x)
def Φ (t : ℝ) (v : Coeff) (x : ℝ) := Ψ v x * (1 - R t v x)

theorem derR (hd : D t v x ≠ 0) : HasDerivAt (R t v) (R₁ t v x) x := by
  have hh := (derA v x).div (derD t v x) hd
  convert hh using 1
  · rfl
  · unfold R₁ D D₁ U
    ring

theorem r₁_pos (ht : 0 < t) (hv : Regular t v) (hx : 0 ≤ x) (hd : D t v x ≠ 0) :
    0 < R₁ t v x := div_pos (mul_pos ht (u_pos hv hx)) (sq_pos_of_ne_zero hd)

/-- Convexity of both ratios on the left follows by a second derivative test. -/
theorem r₁_increases (ht : 0 < t) (hv : Regular t v) (hx : 0 ≤ x)
    (ha : A v x < 0) (hd : D t v x < 0) :
    ∃ d : ℝ, HasDerivAt (R₁ t v) d x ∧ 0 < d := by
  have huv := u_pos hv hx
  have hu : 0 < (2*v.c+6*v.k*x)*J v x - A v x*(2*v.s) := by
    have hc := hv.c
    have hk := hv.k
    have hs := hv.s
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos ha (by positivity)).trans
      (mul_pos (by positivity) (j_pos hv hx)))
  have hn : 0 < D t v x ^ 2 := sq_pos_of_ne_zero hd.ne
  refine ⟨_, ((derU v x).const_mul t).div ((derD t v x).pow 2) hn.ne', ?_⟩
  apply div_pos _ (sq_pos_of_ne_zero hn.ne')
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hg := d₁_pos ht hv hx
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (mul_pos ht huv)
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hd) hg)).trans
    (mul_pos (mul_pos ht hu) hn))

theorem psi_decreases (hv : Regular t v) (hx : 0 < x) (ha : 0 < A v x) :
    ∃ d : ℝ, HasDerivAt (Ψ v) d x ∧ d < 0 := by
  have hp := p_pos hv hx.le
  have hj := j_pos hv hx.le
  have hn := mul_pos ha hj
  refine ⟨_, (hasDerivAt_const x (1:ℝ)).add
    ((derP v x).div ((derA v x).mul (derJ v x)) hn.ne'), ?_⟩
  rw [zero_add]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hn.ne')
  have hu : 0 < P v x ^ 2 + A v x*V v x :=
    add_pos (sq_pos_of_ne_zero hp.ne') (mul_pos ha (v_pos hv hx.le))
  rw [← wronskian] at hu
  have hi := pos_of_mul_pos_right hu hx.le
  linarith only [hi]

theorem r_upper (ht : 0 < t) (hv : Regular t v) (hx : 0 ≤ x)
    (hd : 0 < D t v x) : R t v x < 1 :=
  (div_lt_one hd).mpr (lt_add_of_pos_right _ (mul_pos ht (j_pos hv hx)))

theorem r_lower (ht : 0 < t) (hv : Regular t v) (hx : 0 ≤ x)
    (hd : D t v x < 0) : 1 < R t v x :=
  (one_lt_div_of_neg hd).mpr (lt_add_of_pos_right _ (mul_pos ht (j_pos hv hx)))

theorem phi_decreases (ht : 0 < t) (hv : Regular t v) (hx : 0 < x)
    (ha : 0 < A v x) (hd : 0 < D t v x) :
    ∃ d : ℝ, HasDerivAt (Φ t v) d x ∧ d < 0 := by
  obtain ⟨d,hder,hneg⟩ := psi_decreases hv hx ha
  have hu := sub_pos.mpr (r_upper ht hv hx.le hd)
  have hy : 0 < Ψ v x :=
    add_pos one_pos (div_pos (p_pos hv hx.le) (mul_pos ha (j_pos hv hx.le)))
  have hz := r₁_pos ht hv hx.le hd.ne'
  exact ⟨_,hder.mul ((hasDerivAt_const x (1:ℝ)).sub (derR hd.ne')),
    add_neg (mul_neg_of_neg_of_pos hneg hu) (mul_neg_of_pos_of_neg hy (by linarith only [hz]))⟩

theorem elasticity (hv : Regular t v) (hx : 0 ≤ x) (ha : 0 < A v x) (hd : 0 < D t v x) :
    x*R₁ t v x = Φ t v x * R t v x := by
  have hj := j_pos hv hx
  unfold Φ Ψ R R₁
  rw [p_eq]
  field_simp
  unfold D
  ring

/-- A global sufficient condition via a pointwise positive derivative. -/
theorem asc {f : ℝ → ℝ} {S : Set ℝ} (hc : Convex ℝ S)
    (h : ∀ x ∈ S, ∃ d : ℝ, HasDerivAt f d x ∧ 0 < d) : StrictMonoOn f S := by
  apply strictMonoOn_of_deriv_pos hc
  · intro x hx
    obtain ⟨_,hd,_⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_,hd,hp⟩ := h x (interior_subset hx)
    exact hd.deriv.symm ▸ hp

theorem desc {f : ℝ → ℝ} {S : Set ℝ} (hc : Convex ℝ S)
    (h : ∀ x ∈ S, ∃ d : ℝ, HasDerivAt f d x ∧ d < 0) : StrictAntiOn f S := by
  apply strictAntiOn_of_deriv_neg hc
  · intro x hx
    obtain ⟨_,hd,_⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_,hd,hp⟩ := h x (interior_subset hx)
    exact hd.deriv.symm ▸ hp

theorem zero_up {f : ℝ → ℝ} {a b : ℝ} (ht : a < b) (hc : ContinuousOn f (Set.Icc a b))
    (ha : f a < 0) (hb : 0 < f b) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc ht.le hc (show (0:ℝ) ∈ Set.Icc (f a) (f b) from
    ⟨ha.le,hb.le⟩)
  exact ⟨x, ⟨hx.1.lt_of_ne (by rintro rfl; exact ha.ne h),
    hx.2.lt_of_ne (by rintro rfl; exact hb.ne' h)⟩, h⟩

theorem zero_down {f : ℝ → ℝ} {a b : ℝ} (ht : a < b) (hc : ContinuousOn f (Set.Icc a b))
    (ha : 0 < f a) (hb : f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' ht.le hc (show (0:ℝ) ∈ Set.Icc (f b) (f a) from
    ⟨hb.le,ha.le⟩)
  exact ⟨x, ⟨hx.1.lt_of_ne (by rintro rfl; exact ha.ne' h),
    hx.2.lt_of_ne (by rintro rfl; exact hb.ne h)⟩, h⟩

theorem d_asc (ht : 0 < t) (hv : Regular t v) : StrictMonoOn (D t v) (Set.Ici 0) :=
  asc (convex_Ici _) fun x hx => ⟨_,derD t v x,d₁_pos ht hv hx⟩

theorem quotient_asc (hv : Regular t v) :
    StrictMonoOn (fun x => A v x/J v x) (Set.Ici 0) := by
  apply asc (convex_Ici _)
  intro x hx
  have hj := j_pos hv hx
  exact ⟨_,(derA v x).div (derJ v x) hj.ne',div_pos (u_pos hv hx) (sq_pos_of_ne_zero hj.ne')⟩

theorem root_A (hv : Regular t v) : ∃ u : ℝ, 0 < u ∧ A v u = 0 := by
  let y := max 1 ((v.a+|v.b|)/v.k)
  have hy : 1 ≤ y := le_max_left _ _
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hk := hv.k
  have ha := hv.a
  have hc := hv.c
  have hky : v.a+|v.b| ≤ y*v.k := (div_le_iff₀ hk).mp (le_max_right _ _)
  have hA : 0 < A v y := by
    unfold A
    have H : y ≤ y^2 := by nlinarith only [hy]
    linarith only [mul_le_mul_of_nonneg_right hky (sq_nonneg y),
      mul_le_mul_of_nonneg_left (hy.trans H) ha.le,
      mul_le_mul_of_nonneg_left H (abs_nonneg v.b),
      mul_le_mul_of_nonneg_right (neg_le_abs v.b) hy0.le, mul_pos hc (sq_pos_of_ne_zero hy0.ne')]
  obtain ⟨u,hu,hu'⟩ := zero_up hy0 (fun z _ => (derA v z).continuousAt.continuousWithinAt)
    (by simpa [A] using ha) hA
  exact ⟨u,hu.1,hu'⟩

theorem A_before (hv : Regular t v) {u : ℝ} (hu : A v u = 0) (hx : 0 ≤ x) (hu' : x < u) :
    A v x < 0 := by
  have h := quotient_asc hv hx (hx.trans hu'.le) hu'
  simp only [hu,zero_div] at h
  exact (div_lt_iff₀ (j_pos hv hx)).mp h |>.trans_le (by simp)

theorem A_after (hv : Regular t v) {u : ℝ} (hu : A v u = 0) (hu' : 0 ≤ u) (hx : u < x) :
    0 < A v x := by
  have h := quotient_asc hv hu' (hu'.trans hx.le) hx
  simp only [hu,zero_div] at h
  simpa only [zero_mul] using (lt_div_iff₀ (j_pos hv (hu'.trans hx.le))).mp h

end
end GHUX.Band
