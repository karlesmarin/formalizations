/-
Copyright (c) 2027 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-!
# The minimum number of two-dimensional quotients, for every prime

Idea: a unary natural rule on the test objects is a table on the points of the projective space over `ZMod p`,
linear along each chosen plane; each plane can remove at most `p - 1` degrees of freedom, and the planes spanned
by a point and a later coordinate character remove exactly that many.

Scope: `V = I → ZMod p` with `I` finite and linearly ordered, `p` any prime. Points are the nonzero vectors
whose first nonzero coordinate is one. Objects: one copy of `ZMod p` for each point and one copy of
`(ZMod p)²` for each chosen plane; arrows: all equivariant maps. This is the `p`-analogue of
`Reconstruccion` and `Rango` (which treat `p = 2`). The count of weight-three dependencies is that of the
`p`-ary Hamming code; Mathlib has the Hamming distance but no Hamming code.

Open: which families of planes of minimum size reconstruct (for `p = 2` in dimension three, 28 of 35).

## Main results

* `naturalEquiv`: unary natural rules are the tables compatible with the chosen planes.
* `reconstructs_iff_card`: reconstruction holds iff there are exactly `p ^ r` natural rules.
* `card_points`: `N * (p - 1) = p ^ r - 1`.
* `minimum`: every reconstructing family has `m * (p - 1) ≥ N - r`, and one attains equality.
* `affine_natural`, `affine_not_term`: affine combinations are natural in every arity on these objects.
-/

@[expose] public section

namespace UnarioPrimo

open Finset

variable {p : ℕ} [Fact p.Prime] {I D : Type} [Fintype I] [LinearOrder I]

/-- The character `a` evaluated at `v`. -/
def ev (a v : I → ZMod p) : ZMod p := ∑ i, a i * v i

omit [LinearOrder I] in
theorem ev_add (a u v : I → ZMod p) : ev a (u + v) = ev a u + ev a v := by
  simp [ev, mul_add, sum_add_distrib]

omit [LinearOrder I] in
theorem ev_sub (a u v : I → ZMod p) : ev a (u - v) = ev a u - ev a v := by
  simp [ev, mul_sub, sum_sub_distrib]

omit [LinearOrder I] in
theorem ev_smul (a v : I → ZMod p) (k : ZMod p) : ev a (k • v) = k * ev a v := by
  simp [ev, mul_sum, mul_left_comm]

omit [LinearOrder I] in
theorem ev_zero (a : I → ZMod p) : ev a 0 = 0 := by simp [ev]

omit [LinearOrder I] in
theorem ev_left_add (a b v : I → ZMod p) : ev (a + b) v = ev a v + ev b v := by
  simp [ev, add_mul, sum_add_distrib]

omit [LinearOrder I] in
theorem ev_left_smul (a v : I → ZMod p) (k : ZMod p) : ev (k • a) v = k * ev a v := by
  simp [ev, mul_sum, mul_assoc]

theorem ev_single (a : I → ZMod p) (i : I) (x : ZMod p) : ev a (Pi.single i x) = a i * x := by
  rw [ev, sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

theorem ev_single_left (v : I → ZMod p) (i : I) (x : ZMod p) : ev (Pi.single i x) v = x * v i := by
  rw [ev, sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

/-- The first nonzero coordinate is one. -/
def Normalized (a : I → ZMod p) : Prop := ∃ i, a i = 1 ∧ ∀ j < i, a j = 0

instance : DecidablePred (Normalized (p := p) (I := I)) := fun _ => by
  unfold Normalized
  infer_instance

/-- Points of the projective space: the normalized representatives. -/
abbrev Pt (p : ℕ) [Fact p.Prime] (I : Type) [LinearOrder I] := {a : I → ZMod p // Normalized a}

omit [Fintype I] in
theorem ne_zero (a : Pt p I) : a.val ≠ 0 := by
  obtain ⟨i, hi, _⟩ := a.property
  intro h
  rw [h] at hi
  exact zero_ne_one hi

omit [Fintype I] in
/-- Two normalized representatives that are proportional coincide, and the factor is one. -/
theorem eq_of_smul {a l : Pt p I} {k : ZMod p} (h : l.val = k • a.val) : l = a ∧ k = 1 := by
  obtain ⟨i, ai, az⟩ := a.property
  obtain ⟨j, lj, lz⟩ := l.property
  have hk : k ≠ 0 := by
    intro c
    exact ne_zero l (by rw [h, c, zero_smul])
  have hl (x : I) : l.val x = k * a.val x := by rw [h]; rfl
  have ij : i ≤ j := by
    by_contra c
    rw [hl, az j (not_le.mp c), mul_zero] at lj
    exact zero_ne_one lj
  have ji : j ≤ i := by
    by_contra c
    have e := lz i (not_le.mp c)
    rw [hl, ai, mul_one] at e
    exact hk e
  obtain rfl := le_antisymm ij ji
  have k1 : k = 1 := by rwa [hl, ai, mul_one] at lj
  exact ⟨Subtype.ext (by rw [h, k1, one_smul]), k1⟩

/-- The coordinate character. -/
def unit (i : I) : Pt p I :=
  ⟨Pi.single i 1, i, Pi.single_eq_same _ _, fun _ h => Pi.single_eq_of_ne h.ne _⟩

omit [Fintype I] in
theorem unit_injective : Function.Injective (unit (p := p) (I := I)) := by
  intro i j h
  by_contra c
  have e : (Pi.single i 1 : I → ZMod p) i = (Pi.single j 1 : I → ZMod p) i :=
    congrFun (congrArg Subtype.val h) i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne c] at e
  exact one_ne_zero e

/-- Two distinct points: a base of a plane of characters. -/
structure Plane (p : ℕ) [Fact p.Prime] (I : Type) [LinearOrder I] where
  a : Pt p I
  b : Pt p I
  ne : a ≠ b

def obs (q : Plane p I) (v : I → ZMod p) : ZMod p × ZMod p := (ev q.a.val v, ev q.b.val v)

theorem ev_surj (a : Pt p I) (x : ZMod p) : ∃ v, ev a.val v = x := by
  obtain ⟨i, hi, _⟩ := a.property
  exact ⟨Pi.single i x, by rw [ev_single, hi, one_mul]⟩

/-- The two readings of a plane are independent. -/
theorem onto (q : Plane p I) (x y : ZMod p) : ∃ v, ev q.a.val v = x ∧ ev q.b.val v = y := by
  obtain ⟨i, ai, _⟩ := q.a.property
  have hj : ∃ j, q.b.val j ≠ q.b.val i * q.a.val j := by
    by_contra c
    push Not at c
    exact q.ne (eq_of_smul (a := q.a) (l := q.b) (k := q.b.val i) (funext c)).1.symm
  obtain ⟨j, hj⟩ := hj
  set u : I → ZMod p := Pi.single i 1 with hu
  set w : I → ZMod p := Pi.single j 1 - q.a.val j • u with hw
  have au : ev q.a.val u = 1 := by rw [hu, ev_single, ai, one_mul]
  have bu : ev q.b.val u = q.b.val i := by rw [hu, ev_single, mul_one]
  have aw : ev q.a.val w = 0 := by
    rw [hw, ev_sub, ev_smul, au, ev_single, mul_one, sub_self]
  have bw : ev q.b.val w = q.b.val j - q.b.val i * q.a.val j := by
    rw [hw, ev_sub, ev_smul, bu, ev_single, mul_one, mul_comm]
  have bw0 : ev q.b.val w ≠ 0 := by rw [bw]; exact sub_ne_zero.mpr hj
  refine ⟨x • u + ((y - x * q.b.val i) * (ev q.b.val w)⁻¹) • w, ?_, ?_⟩
  · rw [ev_add, ev_smul, ev_smul, au, aw, mul_one, mul_zero, add_zero]
  · rw [ev_add, ev_smul, ev_smul, bu, inv_mul_cancel_right₀ bw0]
    ring

theorem obs_surj (q : Plane p I) (x : ZMod p × ZMod p) : ∃ v, obs q v = x := by
  obtain ⟨v, h, k⟩ := onto q x.1 x.2
  exact ⟨v, Prod.ext h k⟩

/-- A character vanishing on the kernel of a point is that point. -/
theorem span_one {a l : Pt p I} (h : ∀ v, ev a.val v = 0 → ev l.val v = 0) : l = a := by
  obtain ⟨u, hu⟩ := ev_surj a 1
  have key (v : I → ZMod p) : ev l.val v = ev a.val v * ev l.val u := by
    have z := h (v - ev a.val v • u) (by rw [ev_sub, ev_smul, hu, mul_one, sub_self])
    rwa [ev_sub, ev_smul, sub_eq_zero] at z
  refine (eq_of_smul (k := ev l.val u) (funext fun j => ?_)).1
  have := key (Pi.single j 1)
  simp only [ev_single, mul_one] at this
  rw [this, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A character vanishing on the common kernel of a plane belongs to the plane. -/
theorem span_two {q : Plane p I} {l : Pt p I}
    (h : ∀ v, ev q.a.val v = 0 → ev q.b.val v = 0 → ev l.val v = 0) :
    ∃ s t : ZMod p, l.val = s • q.a.val + t • q.b.val := by
  obtain ⟨u, au, bu⟩ := onto q 1 0
  obtain ⟨w, aw, bw⟩ := onto q 0 1
  refine ⟨ev l.val u, ev l.val w, funext fun j => ?_⟩
  have z := h (Pi.single j 1 - q.a.val j • u - q.b.val j • w)
    (by simp [ev_sub, ev_smul, ev_single, au, aw])
    (by simp [ev_sub, ev_smul, ev_single, bu, bw])
  rw [ev_sub, ev_sub, ev_smul, ev_smul, ev_single, mul_one, sub_sub, sub_eq_zero] at z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [z]
  ring

/-- A unary rule on the chosen objects. -/
structure Rule (p : ℕ) [Fact p.Prime] (I D : Type) [LinearOrder I] where
  one : Pt p I → ZMod p → ZMod p
  two : D → ZMod p × ZMod p → ZMod p × ZMod p

def Equivariance {X Y : Type} [Add X] [Add Y] (s : (I → ZMod p) → X) (t : (I → ZMod p) → Y)
    (h : X → Y) : Prop := ∀ v x, h (x + s v) = h x + t v

def Commutes {X Y : Type} (f : X → X) (g : Y → Y) (h : X → Y) : Prop := ∀ x, h (f x) = g (h x)

/-- All equivariant maps between the chosen objects are preserved. -/
structure Natural (P : D → Plane p I) (F : Rule p I D) : Prop where
  ss : ∀ a b h, Equivariance (ev a.val) (ev b.val) h → Commutes (F.one a) (F.one b) h
  sd : ∀ a d h, Equivariance (ev a.val) (obs (P d)) h → Commutes (F.one a) (F.two d) h
  ds : ∀ d a h, Equivariance (obs (P d)) (ev a.val) h → Commutes (F.two d) (F.one a) h
  dd : ∀ d e h, Equivariance (obs (P d)) (obs (P e)) h → Commutes (F.two d) (F.two e) h

/-- The table is linear on each chosen plane: `c (s a + t b) = s c(a) + t c(b)`. -/
def Compatible (P : D → Plane p I) (c : Pt p I → ZMod p) : Prop :=
  ∀ d (q : Pt p I) (s t : ZMod p), q.val = s • (P d).a.val + t • (P d).b.val →
    c q = s * c (P d).a + t * c (P d).b

def translate (P : D → Plane p I) (c : Pt p I → ZMod p) : Rule p I D where
  one a x := x + c a
  two d x := x + (c (P d).a, c (P d).b)

def readOff (F : Rule p I D) (a : Pt p I) : ZMod p := F.one a 0

omit [Fintype I] in
theorem read_translate (P : D → Plane p I) (c : Pt p I → ZMod p) :
    readOff (translate P c) = c := funext fun _ => zero_add _

variable {P : D → Plane p I} {F : Rule p I D}

theorem one_shift (hf : Natural P F) (a : Pt p I) (x : ZMod p) :
    F.one a x = x + readOff F a := by
  have e : Equivariance (ev a.val) (ev a.val) (fun y => x + y) :=
    fun _ _ => (add_assoc _ _ _).symm
  have h := hf.ss a a _ e 0
  simpa only [readOff, add_zero] using h.symm

theorem two_shift (hf : Natural P F) (d : D) (x : ZMod p × ZMod p) :
    F.two d x = x + (readOff F (P d).a, readOff F (P d).b) := by
  apply Prod.ext
  · exact (hf.ds d (P d).a Prod.fst (fun _ _ => rfl) x).trans (one_shift hf _ _)
  · exact (hf.ds d (P d).b Prod.snd (fun _ _ => rfl) x).trans (one_shift hf _ _)

theorem from_natural (hf : Natural P F) :
    F = translate P (readOff F) ∧ Compatible P (readOff F) := by
  constructor
  · have s : F.one = (translate P (readOff F)).one := funext fun a => funext (one_shift hf a)
    have t : F.two = (translate P (readOff F)).two := funext fun d => funext (two_shift hf d)
    cases F
    exact congrArg₂ Rule.mk s t
  · intro d q s t hq
    have e : Equivariance (obs (P d)) (ev q.val) (fun x => s * x.1 + t * x.2) := by
      intro v x
      simp only [obs, Prod.fst_add, Prod.snd_add, hq, ev_left_add, ev_left_smul]
      ring
    have h := hf.ds d q _ e 0
    rw [two_shift hf] at h
    simpa only [zero_add, Prod.fst_zero, Prod.snd_zero, mul_zero, readOff] using h.symm

variable {c : Pt p I → ZMod p}

theorem ss_ok (P : D → Plane p I) (c : Pt p I → ZMod p) {a l : Pt p I} {h : ZMod p → ZMod p}
    (e : Equivariance (ev a.val) (ev l.val) h) :
    Commutes ((translate P c).one a) ((translate P c).one l) h := by
  have al : l = a := span_one fun v hv => by
    have := e v 0
    rwa [hv, add_zero, left_eq_add] at this
  subst l
  obtain ⟨w, hw⟩ := ev_surj a (c a)
  intro x
  simpa only [translate, hw] using e w x

theorem ds_ok (hc : Compatible P c) {d : D} {l : Pt p I} {h : ZMod p × ZMod p → ZMod p}
    (e : Equivariance (obs (P d)) (ev l.val) h) :
    Commutes ((translate P c).two d) ((translate P c).one l) h := by
  obtain ⟨s, t, hl⟩ := span_two (q := P d) (l := l) fun v ha hb => by
    have := e v 0
    have z : obs (P d) v = 0 := Prod.ext ha hb
    rwa [z, add_zero, left_eq_add] at this
  obtain ⟨w, ha, hb⟩ := onto (P d) (c (P d).a) (c (P d).b)
  have lw : ev l.val w = c l := by
    rw [hc d l s t hl, hl, ev_left_add, ev_left_smul, ev_left_smul, ha, hb]
  intro x
  simpa only [translate, obs, ha, hb, lw] using e w x

theorem to_natural (hc : Compatible P c) : Natural P (translate P c) where
  ss _ _ _ e := ss_ok P c e
  sd a d h e x := by
    apply Prod.ext
    · exact ss_ok P c (a := a) (l := (P d).a) (h := fun y => (h y).1)
        (fun v y => congrArg Prod.fst (e v y)) x
    · exact ss_ok P c (a := a) (l := (P d).b) (h := fun y => (h y).2)
        (fun v y => congrArg Prod.snd (e v y)) x
  ds _ _ _ e := ds_ok hc e
  dd d k h e x := by
    apply Prod.ext
    · exact ds_ok hc (d := d) (l := (P k).a) (h := fun y => (h y).1)
        (fun v y => congrArg Prod.fst (e v y)) x
    · exact ds_ok hc (d := d) (l := (P k).b) (h := fun y => (h y).2)
        (fun v y => congrArg Prod.snd (e v y)) x

/-- Unary natural rules are in bijection with the compatible tables. -/
def naturalEquiv (P : D → Plane p I) :
    {F : Rule p I D // Natural P F} ≃ {c : Pt p I → ZMod p // Compatible P c} where
  toFun F := ⟨readOff F.val, (from_natural F.property).2⟩
  invFun c := ⟨translate P c.val, to_natural c.property⟩
  left_inv F := Subtype.ext (from_natural F.property).1.symm
  right_inv c := Subtype.ext (read_translate P c.val)

/-- The rule given by the action of `v`. -/
def action (P : D → Plane p I) (v : I → ZMod p) : Rule p I D := translate P (fun a => ev a.val v)

theorem table_compatible (P : D → Plane p I) (v : I → ZMod p) :
    Compatible P (fun a => ev a.val v) := by
  intro d q s t hq
  simp only [hq, ev_left_add, ev_left_smul]

theorem action_natural (P : D → Plane p I) (v : I → ZMod p) : Natural P (action P v) :=
  to_natural (table_compatible P v)

theorem action_injective (P : D → Plane p I) : Function.Injective (action P) := by
  intro u v he
  have hh := congrArg readOff he
  simp only [action, read_translate] at hh
  funext i
  have := congrFun hh (unit i)
  simpa only [unit, ev_single_left, one_mul] using this

/-- The natural rules are exactly the translations. -/
def Reconstructs (P : D → Plane p I) : Prop := ∀ F, Natural P F → ∃! v, action P v = F

def Complete (P : D → Plane p I) : Prop :=
  ∀ c : Pt p I → ZMod p, Compatible P c → ∃ v, ∀ a, c a = ev a.val v

theorem criterion (P : D → Plane p I) : Reconstructs P ↔ Complete P := by
  constructor
  · intro recov c ok
    obtain ⟨v, eq, _⟩ := recov _ (to_natural ok)
    have h := congrArg readOff eq
    simp only [action, read_translate] at h
    exact ⟨v, fun a => congrFun h.symm a⟩
  · intro full F hf
    obtain ⟨s, q⟩ := from_natural hf
    obtain ⟨v, hv⟩ := full _ q
    have r : action P v = F := (congrArg (translate P) (funext hv)).symm.trans s.symm
    exact ⟨v, r, fun w hw => action_injective P (hw.trans r.symm)⟩

/-- Reconstruction is the count `p ^ r` of natural rules. -/
theorem reconstructs_iff_card (P : D → Plane p I) :
    Reconstructs P ↔ Nat.card {F : Rule p I D // Natural P F} = p ^ Fintype.card I := by
  classical
  let f : (I → ZMod p) → {F : Rule p I D // Natural P F} :=
    fun v => ⟨action P v, action_natural P v⟩
  have inj : Function.Injective f := fun u v h => action_injective P (congrArg Subtype.val h)
  have : Finite {F : Rule p I D // Natural P F} := Finite.of_equiv _ (naturalEquiv P).symm
  have cv : Nat.card (I → ZMod p) = p ^ Fintype.card I := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  constructor
  · intro h
    have surj : Function.Surjective f := fun F => by
      obtain ⟨v, hv, _⟩ := h F.val F.property
      exact ⟨v, Subtype.ext hv⟩
    rw [← cv]
    exact (Nat.card_eq_of_bijective f ⟨inj, surj⟩).symm
  · intro h F hF
    have bij := (Nat.bijective_iff_injective_and_card f).mpr ⟨inj, cv.trans h.symm⟩
    obtain ⟨v, hv⟩ := bij.2 ⟨F, hF⟩
    have hv' : action P v = F := congrArg Subtype.val hv
    exact ⟨v, hv', fun w hw => action_injective P (hw.trans hv'.symm)⟩

/-! ### Normalizing a nonzero character -/

def supp (x : I → ZMod p) : Finset I := univ.filter fun i => x i ≠ 0

omit [LinearOrder I] in
@[simp] theorem mem_supp {x : I → ZMod p} {i : I} : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

omit [LinearOrder I] in
theorem supp_nonempty {x : I → ZMod p} (hx : x ≠ 0) : (supp x).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact ⟨i, mem_supp.mpr hi⟩

def first (x : I → ZMod p) (hx : x ≠ 0) : I := (supp x).min' (supp_nonempty hx)

theorem first_ne (x : I → ZMod p) (hx : x ≠ 0) : x (first x hx) ≠ 0 :=
  mem_supp.mp (min'_mem _ _)

def normalize (x : I → ZMod p) (hx : x ≠ 0) : Pt p I :=
  ⟨(x (first x hx))⁻¹ • x, first x hx, inv_mul_cancel₀ (first_ne x hx), fun j hj => by
    have : x j = 0 := by
      by_contra c
      exact not_lt.mpr (min'_le _ _ (mem_supp.mpr c)) hj
    simp [this]⟩

theorem normalize_spec (x : I → ZMod p) (hx : x ≠ 0) :
    x = x (first x hx) • (normalize x hx).val := by
  simp [normalize, smul_smul, mul_inv_cancel₀ (first_ne x hx)]

theorem normalize_eq {x : I → ZMod p} (hx : x ≠ 0) {q : Pt p I} {k : ZMod p} (h : x = k • q.val) :
    normalize x hx = q ∧ x (first x hx) = k := by
  have n : (normalize x hx).val = ((x (first x hx))⁻¹ * k) • q.val := by
    rw [mul_smul, ← h]
    rfl
  obtain ⟨e, f⟩ := eq_of_smul n
  exact ⟨e, (inv_mul_eq_one₀ (first_ne x hx)).mp f⟩

omit [Fintype I] in
theorem smul_ne_zero' (q : Pt p I) (k : (ZMod p)ˣ) : (k : ZMod p) • q.val ≠ 0 :=
  smul_ne_zero k.ne_zero (ne_zero q)

/-- Every nonzero character is a unit times a unique point. -/
def scaleEquiv : Pt p I × (ZMod p)ˣ ≃ {x : I → ZMod p // x ≠ 0} where
  toFun z := ⟨(z.2 : ZMod p) • z.1.val, smul_ne_zero' z.1 z.2⟩
  invFun x := (normalize x.val x.property, Units.mk0 _ (first_ne x.val x.property))
  left_inv z := by
    obtain ⟨e, f⟩ := normalize_eq (smul_ne_zero' z.1 z.2) rfl
    exact Prod.ext e (Units.ext f)
  right_inv x := Subtype.ext (normalize_spec x.val x.property).symm

/-- `N * (p - 1) = p ^ r - 1`. -/
theorem card_points : Fintype.card (Pt p I) * (p - 1) = p ^ Fintype.card I - 1 := by
  classical
  have h := Fintype.card_congr (scaleEquiv (p := p) (I := I))
  rw [Fintype.card_prod, ZMod.card_units] at h
  rw [h, Fintype.card_subtype_compl (fun x : I → ZMod p => x = 0), Fintype.card_subtype_eq,
    Fintype.card_fun, ZMod.card]

/-! ### Lower bound -/

omit [Fintype I] in
theorem line_ne_zero (q : Plane p I) (t : (ZMod p)ˣ) : q.a.val + (t : ZMod p) • q.b.val ≠ 0 := by
  intro h
  have e : q.a.val = (-(t : ZMod p)) • q.b.val := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  exact q.ne (eq_of_smul e).1

/-- The discrepancy of a table at the point of the plane on the line `a + t b`. -/
def disc (P : D → Plane p I) (c : Pt p I → ZMod p) (z : D × (ZMod p)ˣ) : ZMod p :=
  let x := (P z.1).a.val + (z.2 : ZMod p) • (P z.1).b.val
  let h := line_ne_zero (P z.1) z.2
  c (normalize x h) -
    (x (first x h))⁻¹ * (c (P z.1).a + (z.2 : ZMod p) * c (P z.1).b)

theorem disc_sub (P : D → Plane p I) (b c : Pt p I → ZMod p) (z : D × (ZMod p)ˣ) :
    disc P (b - c) z = disc P b z - disc P c z := by
  simp only [disc, Pi.sub_apply]
  ring

theorem compatible_of_disc (P : D → Plane p I) (c : Pt p I → ZMod p) (h : ∀ z, disc P c z = 0) :
    Compatible P c := by
  intro d q s t hq
  by_cases ht : t = 0
  · rw [ht, zero_smul, add_zero] at hq
    obtain ⟨e, f⟩ := eq_of_smul hq
    rw [e, f, ht]
    ring
  by_cases hs : s = 0
  · rw [hs, zero_smul, zero_add] at hq
    obtain ⟨e, f⟩ := eq_of_smul hq
    rw [e, f, hs]
    ring
  let u : (ZMod p)ˣ := Units.mk0 (s⁻¹ * t) (mul_ne_zero (inv_ne_zero hs) ht)
  have hx : (P d).a.val + (u : ZMod p) • (P d).b.val = s⁻¹ • q.val := by
    rw [hq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rfl
  obtain ⟨e, f⟩ := normalize_eq (line_ne_zero (P d) u) hx
  have z := h (d, u)
  simp only [disc] at z
  rw [e, f, inv_inv, sub_eq_zero] at z
  rw [z]
  change s * (c (P d).a + s⁻¹ * t * c (P d).b) = _
  rw [mul_add, mul_assoc, mul_inv_cancel_left₀ hs]

/-- The values on the coordinate characters and the discrepancies determine a table. -/
theorem report_injective (h : Complete P) :
    Function.Injective fun c : Pt p I → ZMod p => (fun i => c (unit i), disc P c) := by
  intro b c he
  have ok : Compatible P (b - c) := compatible_of_disc P _ fun z => by
    rw [disc_sub, show disc P b z = disc P c z from congrFun (congrArg Prod.snd he) z, sub_self]
  obtain ⟨v, hv⟩ := h _ ok
  have hz : v = 0 := by
    funext i
    change v i = 0
    have eq : b (unit i) = c (unit i) := congrFun (congrArg Prod.fst he) i
    have hi := hv (unit i)
    rw [Pi.sub_apply, eq, sub_self] at hi
    simp only [unit, ev_single_left, one_mul] at hi
    exact hi.symm
  funext a
  exact sub_eq_zero.mp (by simpa only [hz, ev_zero, Pi.sub_apply] using hv a)

theorem lower_bound [Fintype D] (ok : Reconstructs P) :
    Fintype.card (Pt p I) - Fintype.card I ≤ Fintype.card D * (p - 1) := by
  classical
  have h := Fintype.card_le_of_injective _ (report_injective ((criterion P).mp ok))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_prod,
    ZMod.card_units, ZMod.card, ← pow_add] at h
  have := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h
  omega

/-! ### The construction -/

/-- A plane for each point and each coordinate beyond its support. -/
abbrev Index (p : ℕ) [Fact p.Prime] (I : Type) [LinearOrder I] :=
  {z : Pt p I × I // ∀ j, z.1.val j ≠ 0 → j < z.2}

omit [Fintype I] in
theorem Index.zero (d : Index p I) : d.val.1.val d.val.2 = 0 := by
  by_contra c
  exact lt_irrefl _ (d.property _ c)

def design (d : Index p I) : Plane p I where
  a := d.val.1
  b := unit d.val.2
  ne h := by
    have e := congrFun (congrArg Subtype.val h) d.val.2
    rw [d.zero] at e
    simp [unit] at e

/-- The points that are not coordinate characters. -/
abbrev Large (p : ℕ) [Fact p.Prime] (I : Type) [LinearOrder I] := {q : Pt p I // ¬ ∃ i, unit i = q}

omit [Fintype I] in
theorem third_normalized (d : Index p I) (t : ZMod p) :
    Normalized (d.val.1.val + t • Pi.single d.val.2 1) := by
  obtain ⟨k, hk, hz⟩ := d.val.1.property
  have ki : k < d.val.2 := d.property k (by rw [hk]; exact one_ne_zero)
  refine ⟨k, ?_, fun j hj => ?_⟩
  · simp [hk, Pi.single_eq_of_ne ki.ne]
  · simp [hz j hj, Pi.single_eq_of_ne (hj.trans ki).ne]

def third (z : Index p I × (ZMod p)ˣ) : Large p I :=
  ⟨⟨z.1.val.1.val + (z.2 : ZMod p) • Pi.single z.1.val.2 1, third_normalized z.1 _⟩, by
    rintro ⟨i, hi⟩
    have e := congrArg Subtype.val hi
    obtain ⟨k, hk, _⟩ := z.1.val.1.property
    have ki : k < z.1.val.2 := z.1.property k (by rw [hk]; exact one_ne_zero)
    have at_ (j : I) : (Pi.single i 1 : I → ZMod p) j =
        z.1.val.1.val j + (z.2 : ZMod p) * (Pi.single z.1.val.2 1 : I → ZMod p) j :=
      congrFun e j
    have h1 : i = z.1.val.2 := by
      by_contra c
      have := at_ z.1.val.2
      rw [Pi.single_eq_of_ne (Ne.symm c), Pi.single_eq_same, z.1.zero, zero_add, mul_one] at this
      exact z.2.ne_zero this.symm
    have := at_ k
    rw [h1, Pi.single_eq_of_ne ki.ne, hk, mul_zero, add_zero] at this
    exact zero_ne_one this⟩

omit [Fintype I] in
theorem third_val (z : Index p I × (ZMod p)ˣ) :
    (third z).val.val = z.1.val.1.val + (z.2 : ZMod p) • Pi.single z.1.val.2 1 := rfl

omit [Fintype I] in
theorem third_at (z : Index p I × (ZMod p)ˣ) : (third z).val.val z.1.val.2 = z.2 := by
  rw [third_val]
  simp [z.1.zero]

theorem third_max (z : Index p I × (ZMod p)ˣ) (h : (supp (third z).val.val).Nonempty) :
    (supp (third z).val.val).max' h = z.1.val.2 := by
  refine le_antisymm (max'_le _ _ _ fun j hj => ?_) (le_max' _ _ ?_)
  · by_contra c
    have lt := not_le.mp c
    have y0 : z.1.val.1.val j = 0 := by
      by_contra n
      exact lt_asymm lt (z.1.property j n)
    rw [mem_supp, third_val] at hj
    simp [y0, Pi.single_eq_of_ne lt.ne'] at hj
  · rw [mem_supp, third_at]
    exact z.2.ne_zero

theorem third_bijective : Function.Bijective (third (p := p) (I := I)) := by
  constructor
  · intro z w h
    have hv : (third z).val.val = (third w).val.val := by rw [h]
    have ne : (supp (third z).val.val).Nonempty := supp_nonempty (ne_zero _)
    have hi : z.1.val.2 = w.1.val.2 := by
      rw [← third_max z ne, ← third_max w (hv ▸ ne)]
      simp only [hv]
    have ht : z.2 = w.2 := by
      apply Units.ext
      rw [← third_at z, ← third_at w, hv, hi]
    have hy : z.1.val.1 = w.1.val.1 := by
      apply Subtype.ext
      rw [third_val, third_val, hi, ht] at hv
      exact add_right_cancel hv
    exact Prod.ext (Subtype.ext (Prod.ext hy hi)) ht
  · intro q
    have ne : (supp q.val.val).Nonempty := supp_nonempty (ne_zero _)
    set i := (supp q.val.val).max' ne with hi
    have qi : q.val.val i ≠ 0 := mem_supp.mp (max'_mem _ _)
    have above (j : I) (hj : q.val.val j ≠ 0) : j ≤ i := le_max' _ _ (mem_supp.mpr hj)
    obtain ⟨k, hk, hz⟩ := q.val.property
    have ki : k < i := by
      refine lt_of_le_of_ne (above k (by rw [hk]; exact one_ne_zero)) fun c => q.property ⟨i, ?_⟩
      apply Subtype.ext
      funext j
      change (Pi.single i 1 : I → ZMod p) j = q.val.val j
      rcases lt_trichotomy j i with r | r | r
      · rw [Pi.single_eq_of_ne r.ne, hz j (c ▸ r)]
      · rw [r, Pi.single_eq_same, ← c, hk]
      · rw [Pi.single_eq_of_ne r.ne']
        by_contra n
        exact not_le.mpr r (above j (Ne.symm n))
    let y : Pt p I := ⟨Function.update q.val.val i 0, k, by
      rw [Function.update_of_ne ki.ne, hk], fun j hj => by
      rw [Function.update_of_ne (hj.trans ki).ne, hz j hj]⟩
    have hy : ∀ j, y.val j ≠ 0 → j < i := by
      intro j hj
      change Function.update q.val.val i 0 j ≠ 0 at hj
      by_cases c : j = i
      · rw [c, Function.update_self] at hj
        exact absurd rfl hj
      · rw [Function.update_of_ne c] at hj
        exact lt_of_le_of_ne (above j hj) c
    refine ⟨(⟨(y, i), hy⟩, Units.mk0 _ qi), Subtype.ext (Subtype.ext (funext fun j => ?_))⟩
    change Function.update q.val.val i 0 j + q.val.val i * (Pi.single i 1 : I → ZMod p) j =
      q.val.val j
    by_cases c : j = i
    · rw [c, Function.update_self, Pi.single_eq_same, zero_add, mul_one]
    · rw [Function.update_of_ne c, Pi.single_eq_of_ne c, mul_zero, add_zero]

theorem design_complete : Complete (design (p := p) (I := I)) := by
  intro c ok
  let v : I → ZMod p := fun i => c (unit i)
  refine ⟨v, ?_⟩
  suffices all : ∀ n, ∀ q : Pt p I, (supp q.val).card = n → c q = ev q.val v from
    fun a => all _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hn
    by_cases small : ∃ i, unit i = q
    · obtain ⟨i, rfl⟩ := small
      simp only [unit, ev_single_left, one_mul, v]
    · obtain ⟨⟨d, t⟩, hz⟩ := third_bijective.surjective ⟨q, small⟩
      have hq : q.val = d.val.1.val + (t : ZMod p) • Pi.single d.val.2 1 := by
        rw [← third_val (d, t), hz]
      have lt : (supp d.val.1.val).card < n := by
        rw [← hn]
        have qi : q.val d.val.2 = t := by
          rw [← third_at (d, t), hz]
        refine card_lt_card ((ssubset_iff_of_subset fun j hj => ?_).mpr
          ⟨d.val.2, mem_supp.mpr (by rw [qi]; exact t.ne_zero), by simp [d.zero]⟩)
        rw [mem_supp] at hj ⊢
        have ne : j ≠ d.val.2 := (d.property j hj).ne
        simpa [hq, Pi.single_eq_of_ne ne] using hj
      have h := ok d q 1 t (by rw [one_smul]; exact hq)
      rw [h]
      change 1 * c d.val.1 + (t : ZMod p) * c (unit d.val.2) = _
      rw [ih _ lt d.val.1 rfl, hq, ev_left_add, ev_left_smul, ev_single_left, one_mul, one_mul]

theorem upper_bound : Reconstructs (design (p := p) (I := I)) :=
  (criterion _).mpr design_complete

/-- The construction has exactly `(N - r) / (p - 1)` planes, stated without division. -/
theorem upper_card :
    Fintype.card (Index p I) * (p - 1) = Fintype.card (Pt p I) - Fintype.card I := by
  classical
  have h := Fintype.card_of_bijective (third_bijective (p := p) (I := I))
  rw [Fintype.card_prod, ZMod.card_units] at h
  rw [h, Fintype.card_subtype_compl (fun q : Pt p I => ∃ i, unit i = q)]
  congr 1
  let f : I → {q : Pt p I // ∃ i, unit i = q} := fun i => ⟨unit i, i, rfl⟩
  have bij : Function.Bijective f :=
    ⟨fun _ _ h => unit_injective (congrArg Subtype.val h),
      fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  exact (Fintype.card_of_bijective bij).symm

/-- Exact minimum number of planes: `(N - r) / (p - 1)`. The planes are indexed and may repeat. -/
theorem minimum :
    (∀ (E : Type) [Fintype E] (Q : E → Plane p I), Reconstructs Q →
      Fintype.card (Pt p I) - Fintype.card I ≤ Fintype.card E * (p - 1)) ∧
    (∃ (E : Type) (fe : Fintype E) (Q : E → Plane p I),
      Reconstructs Q ∧
        @Fintype.card E fe * (p - 1) = Fintype.card (Pt p I) - Fintype.card I) :=
  ⟨fun _ _ _ h => lower_bound h, Index p I, inferInstance, design, upper_bound, upper_card⟩

/-- The same in the variables `p` and `r`: the minimum is `((p^r - 1)/(p - 1) - r)/(p - 1)`. -/
theorem minimum_number :
    IsLeast {m | ∃ Q : Fin m → Plane p I, Reconstructs Q}
      (((p ^ Fintype.card I - 1) / (p - 1) - Fintype.card I) / (p - 1)) := by
  classical
  have p1 : 0 < p - 1 := by
    have := (Fact.out : p.Prime).one_lt
    omega
  have N : (p ^ Fintype.card I - 1) / (p - 1) = Fintype.card (Pt p I) := by
    rw [← card_points, Nat.mul_div_cancel _ p1]
  have m : ((p ^ Fintype.card I - 1) / (p - 1) - Fintype.card I) / (p - 1) =
      Fintype.card (Index p I) := by
    rw [N, ← upper_card, Nat.mul_div_cancel _ p1]
  rw [m]
  constructor
  · let e := (Fintype.equivFin (Index p I)).symm
    refine ⟨fun k => design (e k), (criterion _).mpr fun c ok => design_complete c fun d => ?_⟩
    have h := ok (e.symm d)
    simp only [e.apply_symm_apply] at h
    exact h
  · rintro k ⟨Q, hQ⟩
    have h := lower_bound hQ
    rw [← upper_card, Fintype.card_fin] at h
    exact Nat.le_of_mul_le_mul_right h p1

/-! ### Higher arity: affine combinations survive every arrow between these objects -/

omit [Fintype I] [LinearOrder I] in
/-- An equivariant map out of a transitive object commutes with translated affine combinations. -/
theorem affine_arrow {J X Y : Type} [Fintype J] [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod p) X] [Module (ZMod p) Y]
    {s : (I → ZMod p) → X} {r : (I → ZMod p) → Y} {h : X → Y} (surj : ∀ x, ∃ u, s u = x)
    (e : Equivariance s r h) (w : J → ZMod p) (hw : ∑ j, w j = 1) (v : I → ZMod p) (t : J → X) :
    h (s v + ∑ j, w j • t j) = r v + ∑ j, w j • h (t j) := by
  have add (x y : X) : h (x + y) = h x + h y - h 0 := by
    obtain ⟨u, rfl⟩ := surj y
    have a := e u x
    have b := e u 0
    rw [zero_add] at b
    rw [a, b]
    abel
  let f : X →+ Y := AddMonoidHom.mk' (fun x => h x - h 0) fun x y => by
    rw [add]
    abel
  have hf (x : X) : h x = h 0 + f x := (add_sub_cancel _ _).symm
  rw [add_comm (s v), e, hf (∑ j, w j • t j), map_sum]
  simp only [ZMod.map_smul]
  have : ∑ j, w j • h (t j) = h 0 + ∑ j, w j • f (t j) := by
    simp only [fun j => hf (t j), smul_add, sum_add_distrib, ← sum_smul, hw, one_smul]
  rw [this]
  abel

/-- For weights of sum one, `t ↦ v + ∑ wⱼ tⱼ` is natural on all the chosen objects. -/
theorem affine_natural {J : Type} [Fintype J] (P : D → Plane p I) (w : J → ZMod p)
    (hw : ∑ j, w j = 1) (v : I → ZMod p) :
    (∀ (a b : Pt p I) h, Equivariance (ev a.val) (ev b.val) h → ∀ t : J → ZMod p,
      h (ev a.val v + ∑ j, w j • t j) = ev b.val v + ∑ j, w j • h (t j)) ∧
    (∀ (a : Pt p I) d h, Equivariance (ev a.val) (obs (P d)) h → ∀ t : J → ZMod p,
      h (ev a.val v + ∑ j, w j • t j) = obs (P d) v + ∑ j, w j • h (t j)) ∧
    (∀ d (a : Pt p I) h, Equivariance (obs (P d)) (ev a.val) h → ∀ t : J → ZMod p × ZMod p,
      h (obs (P d) v + ∑ j, w j • t j) = ev a.val v + ∑ j, w j • h (t j)) ∧
    (∀ d d' h, Equivariance (obs (P d)) (obs (P d')) h → ∀ t : J → ZMod p × ZMod p,
      h (obs (P d) v + ∑ j, w j • t j) = obs (P d') v + ∑ j, w j • h (t j)) :=
  ⟨fun a _ _ e t => affine_arrow (ev_surj a) e w hw v t,
    fun a _ _ e t => affine_arrow (ev_surj a) e w hw v t,
    fun d _ _ e t => affine_arrow (obs_surj (P d)) e w hw v t,
    fun d _ _ e t => affine_arrow (obs_surj (P d)) e w hw v t⟩

/-- With two nonzero weights the affine rule is not a translated projection. Weights `(2, -1)` for odd `p`
    and `(1, 1, 1)` for `p = 2` satisfy this. -/
theorem affine_not_term {J : Type} [Fintype J] [DecidableEq J] [Nonempty I] (w : J → ZMod p)
    {j k : J} (jk : j ≠ k) (hj : w j ≠ 0) (hk : w k ≠ 0) (v : I → ZMod p) :
    ¬ ∃ (u : I → ZMod p) (i : J), ∀ (a : Pt p I) (t : J → ZMod p),
      ev a.val v + ∑ l, w l • t l = ev a.val u + t i := by
  rintro ⟨u, i, h⟩
  obtain ⟨x⟩ := ‹Nonempty I›
  obtain ⟨l, wl, li⟩ : ∃ l, w l ≠ 0 ∧ i ≠ l := by
    by_cases c : i = j
    · exact ⟨k, hk, c ▸ jk⟩
    · exact ⟨j, hj, c⟩
  have z := h (unit x) 0
  have o := h (unit x) (Pi.single l 1)
  simp only [Pi.zero_apply, smul_zero, sum_const_zero, add_zero] at z
  have s : ∑ m, w m • (Pi.single l 1 : J → ZMod p) m = w l := by
    rw [sum_eq_single l (fun m _ hm => by simp [hm]) (by simp)]
    simp
  rw [s, Pi.single_eq_of_ne li, add_zero, z] at o
  exact wl (add_eq_left.mp o)

end UnarioPrimo

#print axioms UnarioPrimo.naturalEquiv
#print axioms UnarioPrimo.reconstructs_iff_card
#print axioms UnarioPrimo.card_points
#print axioms UnarioPrimo.minimum
#print axioms UnarioPrimo.minimum_number
#print axioms UnarioPrimo.affine_natural
#print axioms UnarioPrimo.affine_not_term
