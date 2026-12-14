/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.BandCalculus

/-!
# Separation of the branches and existence of extrema

The three regions where the level equation can vanish are separated. The sign of Z on the
intermediate intervals excludes additional zeros and allows the intermediate value theorem to be
applied. Rolle gives a critical point on the right branch and, if it exists, on the left one. The
extreme thresholds are strictly separated.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Band
noncomputable section
open Set

variable {t x y T : ℝ} {v w : Coeff}

theorem band_ascent (hxy : x < y) (hs : ∀ z ∈ Icc x y, Safe t v w z)
    (hl : ∀ z ∈ Ioo x y, 0 < L t v w z) : H t v w x < H t v w y := by
  have hh : StrictMonoOn (H t v w) (Icc x y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun z hz => (derH (hs z hz)).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro z hz
    have hu := hs z (Ioo_subset_Icc_self hz)
    rw [(derH hu).deriv]
    exact div_pos (hl z hz) (sq_pos_of_ne_zero hu.1.ne')
  exact hh (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy

theorem band_descent (hxy : x < y) (hs : ∀ z ∈ Icc x y, Safe t v w z)
    (hl : ∀ z ∈ Ioo x y, L t v w z < 0) : H t v w y < H t v w x := by
  have hh : StrictAntiOn (H t v w) (Icc x y) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun z hz => (derH (hs z hz)).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro z hz
    have hu := hs z (Ioo_subset_Icc_self hz)
    rw [(derH hu).deriv]
    exact div_neg_of_neg_of_pos (hl z hz) (sq_pos_of_ne_zero hu.1.ne')
  exact hh (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy

theorem critical_between (hxy : x < y) (hs : ∀ z ∈ Icc x y, Safe t v w z)
    (hx : Z t v w T x = 0) (hy : Z t v w T y = 0) :
    ∃ c ∈ Ioo x y, L t v w c = 0 := by
  have he := ((level_iff (hs x (left_mem_Icc.mpr hxy.le))).mp hx).trans
    ((level_iff (hs y (right_mem_Icc.mpr hxy.le))).mp hy).symm
  obtain ⟨c,hc,h⟩ := exists_deriv_eq_zero hxy
    (fun z hz => (derH (hs z hz)).continuousAt.continuousWithinAt) he
  have hu := hs c (Ioo_subset_Icc_self hc)
  rw [(derH hu).deriv] at h
  exact ⟨c,hc,(div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ hu.1.ne')⟩

theorem inter_poles (g : Chart t v w) (ht : 0 < T) (hx : x ∈ Icc g.l g.m) :
    0 < Z t v w T x := by
  have hx0 := g.pl.nonneg.trans hx.1
  have ha := hx.2.trans_lt g.ma
  have hu := mul_pos_of_neg_of_neg (A_before g.left g.za hx0 ha)
    (A_before g.right g.zb hx0 (ha.trans g.ab))
  have hd := g.pl.value.trans ((d_asc g.ht g.left).monotoneOn g.pl.nonneg hx0 hx.1)
  have he : F t v w x ≤ 0 := by
    rcases hx0.eq_or_lt with h | h
    · simp [← h,F]
    have hn := (d_asc g.ht g.right).monotoneOn hx0 g.pm.nonneg hx.2
    rw [g.pm.vanishes (h.trans_le hx.2)] at hn
    exact mul_nonpos_of_nonneg_of_nonpos hx0 (mul_nonpos_of_nonneg_of_nonpos hd hn)
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos ht.le he).trans_lt (mul_pos (k_pos g) hu))

theorem inter_roots (g : Chart t v w) (ht : 0 < T) (hx : x ∈ Icc g.a g.b) :
    Z t v w T x < 0 := by
  have hx0 := (a_pos g).trans_le hx.1
  have hm := g.ma.trans_le hx.1
  have hv : 0 ≤ A v x := by
    rcases hx.1.eq_or_lt with h | h
    · exact (h ▸ g.za).ge
    · exact (A_after g.left g.za (a_pos g).le h).le
  have hw : A w x ≤ 0 := by
    rcases hx.2.eq_or_lt with h | h
    · rw [h,g.zb]
    · exact (A_before g.right g.zb hx0.le h).le
  have hf : 0 < F t v w x := mul_pos hx0 (mul_pos
    (D_after g.ht g.left g.pl (g.lm.trans_lt hm)) (D_after g.ht g.right g.pm hm))
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (k_pos g).le
    (mul_nonpos_of_nonneg_of_nonpos hv hw)).trans_lt (mul_pos ht hf))

theorem all_ranges (g : Chart t v w) (ht : 0 < T) (hx : 0 < x) (hz : Z t v w T x = 0) :
    x ∈ Ioo 0 g.l ∨ x ∈ Ioo g.m g.a ∨ g.b < x := by
  rcases lt_or_ge x g.l with hl | hl
  · exact Or.inl ⟨hx,hl⟩
  have hm : g.m < x := lt_of_not_ge fun h => (inter_poles g ht ⟨hl,h⟩).ne' hz
  rcases lt_or_ge x g.a with ha | ha
  · exact Or.inr (Or.inl ⟨hm,ha⟩)
  exact Or.inr (Or.inr (lt_of_not_ge fun h => (inter_roots g ht ⟨ha,h⟩).ne hz))

theorem left_pair (g : Chart t v w) (ht : 0 < T) (hx : x ∈ Ioo 0 g.l) (h : H t v w x < T) :
    (∃ u ∈ Ioo 0 x, Z t v w T u = 0) ∧ (∃ z ∈ Ioo x g.l, Z t v w T z = 0) := by
  have hz : 0 < Z t v w T 0 := by
    simp only [Z,F,zero_mul,mul_zero,sub_zero]
    exact mul_pos (k_pos g) (mul_pos_of_neg_of_neg
      (A_before g.left g.za le_rfl (a_pos g)) (A_before g.right g.zb le_rfl (b_pos g)))
  have hn := (level_lt (safe_left g hx)).mpr h
  have hp := inter_poles g ht (left_mem_Icc.mpr g.lm)
  exact ⟨zero_down hx.1 (Z_cont _ _ _ _).continuousOn hz hn,
    zero_up hx.2 (Z_cont _ _ _ _).continuousOn hn hp⟩

theorem right_pair (g : Chart t v w) (ht : 0 < T) (hx : g.b < x) (h : T < H t v w x) :
    (∃ u ∈ Ioo g.b x, Z t v w T u = 0) ∧ (∃ z ∈ Ioi x, Z t v w T z = 0) := by
  have hn := inter_roots g ht (right_mem_Icc.mpr g.ab.le)
  have hp := (level_gt (safe_right g hx)).mpr h
  let y := max x (K v w/T) + 1
  have hxy : x < y := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have hky : K v w / T < y := lt_add_of_le_of_pos (le_max_right _ _) one_pos
  have hy : H t v w y < T := by
    apply (div_lt_iff₀ ((b_pos g).trans (hx.trans hxy))).mpr
    exact (right_Y g (hx.trans hxy)).2.trans (by
      rw [mul_comm]
      exact (div_lt_iff₀ ht).mp hky)
  have hzy := (level_lt (safe_right g (hx.trans hxy))).mpr hy
  obtain ⟨z,hz,hf⟩ := zero_down hxy (Z_cont _ _ _ _).continuousOn hp hzy
  exact ⟨zero_up hx (Z_cont _ _ _ _).continuousOn hn hp,⟨z,hz.1,hf⟩⟩

theorem left_critical (g : Chart t v w) (hl : 0 < g.l) :
    ∃ c ∈ Ioo 0 g.l, L t v w c = 0 := by
  let x := g.l/2
  have hx : x ∈ Ioo 0 g.l := ⟨by unfold x; linarith only [hl],by unfold x; linarith only [hl]⟩
  have ht : 0 < H t v w x := div_pos ((k_pos g).trans (left_Y g hx)) hx.1
  obtain ⟨⟨u,hu,hu'⟩,z,hz,hz'⟩ := left_pair g (show 0 < H t v w x + 1 by linarith only [ht])
    hx (lt_add_one _)
  have hs : ∀ y ∈ Icc u z, y ∈ Ioo 0 g.l :=
    fun y hy => ⟨hu.1.trans_le hy.1,hy.2.trans_lt hz.2⟩
  obtain ⟨c,hc,h⟩ := critical_between (hu.2.trans hz.1) (fun y hy => safe_left g (hs y hy)) hu' hz'
  exact ⟨c,hs c (Ioo_subset_Icc_self hc),h⟩

theorem right_critical (g : Chart t v w) : ∃ c ∈ Ioi g.b, M t v w c = 0 := by
  let x := g.b+1
  have hx : g.b < x := lt_add_one _
  have ht : 0 < H t v w x := div_pos (right_Y g hx).1 ((b_pos g).trans hx)
  obtain ⟨⟨u,hu,hu'⟩,z,hz,hz'⟩ := right_pair g (half_pos ht) hx (half_lt_self ht)
  have hs : ∀ y ∈ Icc u z, g.b < y := fun y hy => hu.1.trans_le hy.1
  obtain ⟨c,hc,h⟩ := critical_between (hu.2.trans hz) (fun y hy => safe_right g (hs y hy)) hu' hz'
  have hbc := hs c (Ioo_subset_Icc_self hc)
  rw [right_factor g hbc] at h
  exact ⟨c,hbc,(mul_eq_zero.mp h).resolve_left (right_Y g hbc).1.ne'⟩

theorem separated (g : Chart t v w) (hx : x ∈ Ioo 0 g.l) (hy : g.b < y) :
    H t v w y < H t v w x := by
  have hxy := (((hx.2.trans_le g.lm).trans g.ma).trans g.ab).trans hy
  have hy0 := (b_pos g).trans hy
  exact (div_lt_div_of_pos_right (right_Y g hy).2 hy0).trans
    ((div_lt_div_of_pos_left (k_pos g) hx.1 hxy).trans
      (div_lt_div_of_pos_right (left_Y g hx) hx.1))

end
end GHUX.Band
