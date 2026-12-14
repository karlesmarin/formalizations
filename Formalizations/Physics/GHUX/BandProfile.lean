/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.BandRegions

/-!
# Multiset of orders and nondegenerate extrema

The multiset of analytic orders lists each real root only once. Level equations with a single
nondegenerate critical point have two simple roots, one double root or none on the branch
considered. The intermediate branch always has one simple root.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Band
noncomputable section
open Set

/-- Each real root is listed once. Its analytic order supplies the multiplicity. -/
def Shape {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (S : Set ℝ) (m : Multiset ℕ∞) : Prop :=
  ∃ r : Multiset ℝ, r.Nodup ∧ (∀ x, x ∈ r ↔ x ∈ S ∧ f x = 0) ∧ r.map (analyticOrderAt f) = m

def extra (u v : ℝ) : Multiset ℕ∞ := if u < v then {1,1} else if u = v then {2} else 0

variable {t x y T c : ℝ} {v w : Coeff} {S Q : Set ℝ} {f : ℝ → ℝ} {m n : Multiset ℕ∞}

theorem shape_empty (h : ∀ x ∈ S, f x ≠ 0) : Shape f S 0 := by
  refine ⟨0,by simp,fun x => ?_,by simp⟩
  simp only [Multiset.notMem_zero,false_iff,not_and]
  exact h x

theorem shape_single {i : ℕ∞} (hx : x ∈ S) (hz : f x = 0)
    (hu : ∀ y ∈ S, f y = 0 → y = x) (hi : analyticOrderAt f x = i) : Shape f S {i} := by
  refine ⟨{x},by simp,fun y => ?_,by simp [hi]⟩
  rw [Multiset.mem_singleton]
  exact ⟨fun h => h.symm ▸ And.intro hx hz,fun h => hu y h.1 h.2⟩

theorem shape_union (ha : Shape f S m) (hb : Shape f Q n) (hd : Disjoint S Q) :
    Shape f (S ∪ Q) (m + n) := by
  obtain ⟨a,hn,he,hm⟩ := ha
  obtain ⟨b,hk,hf,hq⟩ := hb
  refine ⟨a+b,Multiset.nodup_add.mpr ⟨hn,hk,?_⟩,fun x => ?_,by rw [Multiset.map_add,hm,hq]⟩
  · exact Multiset.disjoint_left.mpr fun {x} hx hy =>
      Set.disjoint_left.mp hd ((he x).mp hx).1 ((hf x).mp hy).1
  · rw [Multiset.mem_add,he,hf,mem_union,or_and_right]

theorem shape_cover (ha : Shape f S m) (hs : S ⊆ Q)
    (hc : ∀ x ∈ Q, f x = 0 → x ∈ S) : Shape f Q m := by
  obtain ⟨r,hr,he,hm⟩ := ha
  refine ⟨r,hr,fun x => (he x).trans ?_,hm⟩
  exact ⟨fun h => ⟨hs h.1,h.2⟩,fun h => ⟨hc x h.1 h.2,h.2⟩⟩

theorem shape_middle (g : Chart t v w) (ht : 0 < T) :
    Shape (Z t v w T) (Ioo g.m g.a) {1} := by
  have hp := inter_poles g ht (right_mem_Icc.mpr g.lm)
  have hn := inter_roots g ht (left_mem_Icc.mpr g.ab.le)
  obtain ⟨u,hu,hz⟩ := zero_down g.ma (Z_cont _ _ _ _).continuousOn hp hn
  have hd : StrictAntiOn (H t v w) (Ioo g.m g.a) := by
    refine desc (convex_Ioo _ _) fun y hy => ?_
    have h := safe_middle g hy
    exact ⟨_,derH h,div_neg_of_neg_of_pos (middle_falling g hy) (sq_pos_of_ne_zero h.1.ne')⟩
  refine shape_single hu hz ?_ (order_simple (safe_middle g hu) hz (middle_falling g hu).ne)
  intro y hy he
  exact hd.injOn hy hu (((level_iff (safe_middle g hy)).mp he).trans
    ((level_iff (safe_middle g hu)).mp hz).symm)

private theorem pairs_bracket (hs : S.OrdConnected) (hh : ∀ z ∈ S, Safe t v w z)
    (hc : ∀ z ∈ S, L t v w z = 0 → z = c) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x < y) (hu : Z t v w T x = 0) (hv : Z t v w T y = 0) : x < c ∧ c < y := by
  obtain ⟨z,hz,h⟩ := critical_between hxy (fun z hz => hh z (hs.out hx hy hz)) hu hv
  exact hc z (hs.out hx hy (Ioo_subset_Icc_self hz)) h ▸ hz

theorem shape_pair (hs : S.OrdConnected) (hh : ∀ z ∈ S, Safe t v w z)
    (hc : ∀ z ∈ S, L t v w z = 0 → z = c)
    (hx : x ∈ S) (hy : y ∈ S) (hxc : x < c) (hcy : c < y)
    (hu : Z t v w T x = 0) (hv : Z t v w T y = 0) :
    Shape (Z t v w T) S {1,1} := by
  have hi := order_simple (hh x hx) hu (fun h => hxc.ne (hc x hx h))
  have hj := order_simple (hh y hy) hv (fun h => hcy.ne' (hc y hy h))
  have hn := (hxc.trans hcy).ne
  refine ⟨{x,y},by simp [hn],fun z => ?_,by simp [hi,hj]⟩
  change z ∈ x ::ₘ ({y} : Multiset ℝ) ↔ _
  simp only [Multiset.mem_cons,Multiset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨hx,hu⟩
    · exact ⟨hy,hv⟩
  · rintro ⟨hz,h⟩
    rcases lt_or_ge z c with hzc | hcz
    · left
      rcases lt_trichotomy z x with he | he | he
      · exact (hxc.not_ge (pairs_bracket hs hh hc hz hx he h hu).2.le).elim
      · exact he
      · exact (hzc.not_ge (pairs_bracket hs hh hc hx hz he hu h).2.le).elim
    · right
      rcases lt_trichotomy z y with he | he | he
      · exact (hcz.not_gt (pairs_bracket hs hh hc hz hy he h hv).1).elim
      · exact he
      · exact (hcy.not_ge (pairs_bracket hs hh hc hy hz he hv h).1.le).elim

theorem shape_double (hs : S.OrdConnected) (hh : ∀ z ∈ S, Safe t v w z)
    (hc : ∀ z ∈ S, L t v w z = 0 → z = c) (hx : c ∈ S) (hz : H t v w c = T)
    (hl : L t v w c = 0) {d : ℝ} (hd : HasDerivAt (L t v w) d c) (hn : d ≠ 0) :
    Shape (Z t v w T) S {2} := by
  have hu := (level_iff (hh c hx)).mpr hz
  refine shape_single hx hu ?_ (order_double (hh c hx) hu hl hd hn)
  intro y hy he
  rcases lt_trichotomy y c with hl' | hl' | hl'
  · exact (lt_irrefl _ (pairs_bracket hs hh hc hy hx hl' he hu).2).elim
  · exact hl'
  · exact (lt_irrefl _ (pairs_bracket hs hh hc hx hy hl' hu he).1).elim

theorem shape_left (g : Chart t v w) (hc : c ∈ Ioo 0 g.l) (hl : L t v w c = 0)
    (ht : 0 < T) : Shape (Z t v w T) (Ioo 0 g.l) (extra (H t v w c) T) := by
  have hm : StrictMonoOn (L t v w) (Ioo 0 g.l) :=
    asc (convex_Ioo _ _) (fun _ hx => left_rising g hx)
  have hu : ∀ z ∈ Ioo 0 g.l, L t v w z = 0 → z = c :=
    fun z hz h => hm.injOn hz hc (h.trans hl.symm)
  have hs : ∀ z ∈ Ioo 0 g.l, Safe t v w z := fun _ hz => safe_left g hz
  unfold extra
  split_ifs with h he
  · obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := left_pair g ht hc h
    exact shape_pair ordConnected_Ioo hs hu ⟨hx.1,hx.2.trans hc.2⟩ ⟨hc.1.trans hy.1,hy.2⟩
      hx.2 hy.1 hx' hy'
  · obtain ⟨d,hd,hd'⟩ := left_rising g hc
    exact shape_double ordConnected_Ioo hs hu hc he hl hd hd'.ne'
  · apply shape_empty
    intro x hx hz
    have hf := (level_iff (hs x hx)).mp hz
    rcases lt_trichotomy x c with hxc | hxc | hxc
    · have hlt : H t v w c < H t v w x := by
        apply band_descent hxc (fun z hz => hs z (ordConnected_Ioo.out hx hc hz))
        intro z hz
        exact (hm (ordConnected_Ioo.out hx hc (Ioo_subset_Icc_self hz)) hc hz.2).trans_eq hl
      exact h (hlt.trans_eq hf)
    · exact he (hxc ▸ hf)
    · have hlt : H t v w c < H t v w x := by
        apply band_ascent hxc (fun z hz => hs z (ordConnected_Ioo.out hc hx hz))
        intro z hz
        exact hl.symm.trans_lt (hm hc (ordConnected_Ioo.out hc hx (Ioo_subset_Icc_self hz)) hz.1)
      exact h (hlt.trans_eq hf)

theorem shape_right (g : Chart t v w) (hc : g.b < c) (hl : M t v w c = 0)
    (ht : 0 < T) : Shape (Z t v w T) (Ioi g.b) (extra T (H t v w c)) := by
  have hm : StrictAntiOn (M t v w) (Ioi g.b) :=
    desc (convex_Ioi _) (fun _ hx => right_falling g hx)
  have hu : ∀ z ∈ Ioi g.b, L t v w z = 0 → z = c := by
    intro z hz h
    rw [right_factor g hz] at h
    exact hm.injOn hz hc (((mul_eq_zero.mp h).resolve_left (right_Y g hz).1.ne').trans hl.symm)
  have hs : ∀ z ∈ Ioi g.b, Safe t v w z := fun _ hz => safe_right g hz
  unfold extra
  split_ifs with h he
  · obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := right_pair g ht hc h
    exact shape_pair ordConnected_Ioi hs hu hx.1 (hc.trans hy) hx.2 hy hx' hy'
  · obtain ⟨d,hd,hd'⟩ := right_zero g hc hl
    have hh : L t v w c = 0 := by rw [right_factor g hc,hl,mul_zero]
    exact shape_double ordConnected_Ioi hs hu hc he.symm hh hd hd'.ne
  · apply shape_empty
    intro x hx hz
    have hf := (level_iff (hs x hx)).mp hz
    rcases lt_trichotomy x c with hxc | hxc | hxc
    · have hlt : H t v w x < H t v w c := by
        apply band_ascent hxc (fun z hz => hs z (ordConnected_Ioi.out hx hc hz))
        intro z hz
        have hzb := ordConnected_Ioi.out hx hc (Ioo_subset_Icc_self hz)
        rw [right_factor g hzb]
        exact mul_pos (right_Y g hzb).1 (hl.symm.trans_lt (hm hzb hc hz.2))
      exact h (hf.symm.trans_lt hlt)
    · exact he (hxc ▸ hf.symm)
    · have hlt : H t v w x < H t v w c := by
        apply band_descent hxc (fun z hz => hs z (ordConnected_Ioi.out hc hx hz))
        intro z hz
        have hzb := ordConnected_Ioi.out hc hx (Ioo_subset_Icc_self hz)
        rw [right_factor g hzb]
        exact mul_neg_of_pos_of_neg (right_Y g hzb).1 ((hm hc hzb hz.1).trans_eq hl)
      exact h (hf.symm.trans_lt hlt)

/-- A nonvanishing analytic factor preserves the orders, also for complex-valued data. -/
theorem shape_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b u : ℝ → E} (h : Shape f S m) (hf : ∀ x ∈ S, AnalyticAt ℝ f x)
    (hu : ∀ x ∈ S, AnalyticAt ℝ u x) (hn : ∀ x ∈ S, u x ≠ 0)
    (he : ∀ x, b x = f x • u x) : Shape b S m := by
  obtain ⟨r,hr,hz,ho⟩ := h
  have heq : b = f • u := funext he
  refine ⟨r,hr,fun x => (hz x).trans ?_,Eq.trans (Multiset.map_congr rfl ?_) ho⟩
  · rw [he,smul_eq_zero]
    exact ⟨fun h => ⟨h.1,Or.inl h.2⟩,fun h => ⟨h.1,h.2.resolve_right (hn x h.1)⟩⟩
  · intro x hx
    have hs := ((hz x).mp hx).1
    rw [heq,analyticOrderAt_smul (hf x hs) (hu x hs),
      (hu x hs).analyticOrderAt_eq_zero.mpr (hn x hs),add_zero]

/-- A missing upper threshold represents infinity. -/
def upperExtra (hi : Option ℝ) (T : ℝ) : Multiset ℕ∞ :=
  match hi with
  | none => 0
  | some x => extra x T

def orders (lo : ℝ) (hi : Option ℝ) (T : ℝ) : Multiset ℕ∞ :=
  {1} + extra T lo + upperExtra hi T

def count (lo : ℝ) (hi : Option ℝ) (T : ℝ) : ℕ :=
  1 + (if T ≤ lo then 2 else 0) +
    match hi with
    | none => 0
    | some x => if x ≤ T then 2 else 0

private theorem sum_extra (x y : ℝ) :
    (extra x y).sum = if x ≤ y then 2 else 0 := by
  rcases lt_trichotomy x y with h | h | h
  · simp [extra,h,h.le,one_add_one_eq_two]
  · simp [extra,h]
  · simp [extra,h.not_gt,h.ne',h.not_ge]

theorem band_count (lo : ℝ) (hi : Option ℝ) (T : ℝ) (hsep : ∀ y, hi = some y → lo < y) :
    (orders lo hi T).sum = count lo hi T ∧ (count lo hi T = 1 ∨ count lo hi T = 3) := by
  constructor
  · cases hi <;> simp [orders,upperExtra,count,sum_extra,apply_ite Nat.cast,add_assoc]
  · cases hi with
    | none => unfold count; split_ifs <;> norm_num
    | some y =>
      have hy := hsep y rfl
      simp only [count]
      split_ifs with h h' <;> norm_num
      exact hy.not_ge (h'.trans h)

private theorem global_shape (g : Chart t v w) {lo : ℝ} {hi : Option ℝ}
    (ht : 0 < T) (hr : Shape (Z t v w T) (Ioi g.b) (extra T lo))
    (hl : Shape (Z t v w T) (Ioo 0 g.l) (upperExtra hi T)) :
    Shape (Z t v w T) (Ioi 0) (orders lo hi T) := by
  have hd : Disjoint (Ioo g.m g.a) (Ioi g.b) :=
    Set.disjoint_left.mpr fun _ hy hz => (hy.2.trans g.ab).not_ge (le_of_lt hz)
  have he : Disjoint (Ioo g.m g.a ∪ Ioi g.b) (Ioo 0 g.l) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hm := hy.2.trans_le g.lm
    rcases hx with hx | hx
    · exact hm.not_ge hx.1.le
    · exact (hm.trans (g.ma.trans g.ab)).not_ge (le_of_lt hx)
  refine shape_cover (shape_union (shape_union (shape_middle g ht) hr hd) hl he) ?_ ?_
  · rintro x ((hx | hx) | hx)
    · exact g.pm.nonneg.trans_lt hx.1
    · exact (b_pos g).trans hx
    · exact hx.1
  · intro x hx hz
    rcases all_ranges g ht hx hz with hy | hy | hy
    · exact Or.inr hy
    · exact Or.inl (Or.inl hy)
    · exact Or.inl (Or.inr hy)

/-- Full classification, with both simple roots and threshold double roots. -/
theorem thresholds (g : Chart t v w) :
    ∃ (lo : ℝ) (hi : Option ℝ), 0 < lo ∧ (∀ y, hi = some y → lo < y) ∧
      (hi ≠ none ↔ 0 < g.l) ∧
      ∀ T : ℝ, 0 < T → Shape (Z t v w T) (Ioi 0) (orders lo hi T) := by
  obtain ⟨c,hc,h⟩ := right_critical g
  have hpos : 0 < H t v w c := div_pos (right_Y g hc).1 (safe_right g hc).1
  by_cases hl : 0 < g.l
  · obtain ⟨d,hd,h'⟩ := left_critical g hl
    refine ⟨_,some (H t v w d),hpos,?_,by simp [hl],fun T ht =>
      global_shape g ht (shape_right g hc h ht) (shape_left g hd h' ht)⟩
    intro y hy
    cases hy
    exact separated g hd hc
  · refine ⟨_,none,hpos,by simp,by simp [hl],fun T ht =>
      global_shape g ht (shape_right g hc h ht) (shape_empty ?_)⟩
    exact fun _ hx => (hl (hx.1.trans hx.2)).elim

end
end GHUX.Band
