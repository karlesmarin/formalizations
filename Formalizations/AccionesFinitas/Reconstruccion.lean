/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Basic

/-!
# How many two-bit quotients reconstruct an action from the one-bit readings

Binary switches indexed by I. Each nonempty finite subset of I determines a one-bit object by parity. Chosen
two-bit objects are added, with all maps preserving the action. The two bits of each two-bit object are
independent. We compute when every natural rule is induced by a single element, and the exact minimum for
finite I. The reconstruction on the full category of actions is discussed by Phillips (2021), Theorem 65,
doi:10.1371/journal.pcbi.1008641.

## Main results

* `naturalEquiv`: natural rules are equivalent to the tables satisfying the chosen parities.
* `criterion`: reconstruction holds if and only if every admitted table comes from a vector.
* `minimum`: lower bound and explicit construction with 2^r - 1 - r two-bit objects.
* `coverage`: with at least two switches every one-bit reading must occur in some plane.
* `design_sizes`: for two, three and four switches the designs have 1, 4 and 11 two-bit objects.
-/

@[expose] public section

namespace Reconstruccion

open Finset

abbrev B := ZMod 2
abbrev V (I : Type) := I → B
abbrev L (I : Type) := {s : Finset I // s ≠ ∅}

variable {I D : Type}

def ev (a : L I) (v : V I) : B := ∑ i ∈ a.val, v i

def unitLabel (i : I) : L I := ⟨{i}, singleton_ne_empty i⟩

@[simp] theorem ev_unit (i : I) (v : V I) : ev (unitLabel i) v = v i := by
  simp [ev, unitLabel]

theorem ev_add (a : L I) (u v : V I) : ev a (u + v) = ev a u + ev a v := by
  simp [ev, sum_add_distrib]

/-- Independence of the two readings, stated as joint surjectivity. The third label records their sum,
    which is also available as a one-bit object. -/
structure Plane (I : Type) where
  a : L I
  b : L I
  c : L I
  third : ∀ v, ev c v = ev a v + ev b v
  onto : ∀ x y, ∃ v, ev a v = x ∧ ev b v = y

def obs (p : Plane I) (v : V I) : B × B := (ev p.a v, ev p.b v)

/-- Output functions are not restricted to permutations, and equivariance is not assumed at the
    outset. -/
structure Rule (I D : Type) where
  one : L I → B → B
  two : D → B × B → B × B

def Equivariance {X Y : Type} [Add X] [Add Y] (s : V I → X) (t : V I → Y)
    (h : X → Y) : Prop := ∀ v x, h (x + s v) = h x + t v

def Commutes {X Y : Type} (f : X → X) (g : Y → Y) (h : X → Y) : Prop :=
  ∀ x, h (f x) = g (h x)

/-- All maps are preserved, including those between two two-bit objects. -/
structure Natural (P : D → Plane I) (F : Rule I D) : Prop where
  ss : ∀ a b h, Equivariance (ev a) (ev b) h → Commutes (F.one a) (F.one b) h
  sd : ∀ a d h, Equivariance (ev a) (obs (P d)) h → Commutes (F.one a) (F.two d) h
  ds : ∀ d a h, Equivariance (obs (P d)) (ev a) h → Commutes (F.two d) (F.one a) h
  dd : ∀ d e h, Equivariance (obs (P d)) (obs (P e)) h → Commutes (F.two d) (F.two e) h

def Parity (P : D → Plane I) (b : L I → B) : Prop :=
  ∀ d, b (P d).c = b (P d).a + b (P d).b

def translate (P : D → Plane I) (b : L I → B) : Rule I D where
  one a x := x + b a
  two d x := x + (b (P d).a, b (P d).b)

def readOff (F : Rule I D) (a : L I) : B := F.one a 0

def action (P : D → Plane I) (v : V I) := translate P (fun a => ev a v)

theorem read_translate (P : D → Plane I) (b : L I → B) :
    readOff (translate P b) = b := by
  funext a
  exact zero_add _

theorem action_injective (P : D → Plane I) : Function.Injective (action P) := by
  intro u v he
  have hh := congrArg readOff he
  simp only [action, read_translate] at hh
  funext i
  simpa only [ev_unit] using congrFun hh (unitLabel i)

variable {P : D → Plane I} {F : Rule I D}

theorem one_shift (hf : Natural P F) (a : L I) (x : B) :
    F.one a x = x + readOff F a := by
  have e : Equivariance (ev a) (ev a) (fun y => x + y) :=
    fun _ _ => (add_assoc _ _ _).symm
  have h := hf.ss a a _ e 0
  simpa only [readOff, add_zero] using h.symm

theorem two_shift (hf : Natural P F) (d : D) (x : B × B) :
    F.two d x = x + (readOff F (P d).a, readOff F (P d).b) := by
  apply Prod.ext
  · exact (hf.ds d (P d).a Prod.fst (fun _ _ => rfl) x).trans (one_shift hf _ _)
  · exact (hf.ds d (P d).b Prod.snd (fun _ _ => rfl) x).trans (one_shift hf _ _)

theorem from_natural (hf : Natural P F) : F = translate P (readOff F) ∧ Parity P (readOff F) := by
  constructor
  · have s : F.one = (translate P (readOff F)).one :=
      funext fun a => funext (one_shift hf a)
    have t : F.two = (translate P (readOff F)).two :=
      funext fun d => funext (two_shift hf d)
    cases F
    exact congrArg₂ Rule.mk s t
  · intro d
    have e : Equivariance (obs (P d)) (ev (P d).c) (fun x => x.1 + x.2) := by
      intro v x
      simp only [obs, Prod.fst_add, Prod.snd_add, (P d).third]
      exact add_add_add_comm _ _ _ _
    have h := hf.ds d _ _ e 0
    rw [two_shift hf] at h
    simpa only [zero_add, Prod.fst_zero, Prod.snd_zero, readOff] using h.symm

section Coordinates

variable [DecidableEq I]

def pulse (i : I) (x : B) : V I := fun j => if j = i then x else 0

theorem ev_pulse (a : L I) (i : I) (x : B) :
    ev a (pulse i x) = if i ∈ a.val then x else 0 :=
  sum_ite_eq' a.val i (fun _ => x)

theorem ev_hits_one (a : L I) : ∃ v, ev a v = 1 := by
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr a.property
  exact ⟨pulse i 1, by simp [ev_pulse, hi]⟩

theorem ev_ext {a b : L I} (h : ∀ v, ev a v = ev b v) : a = b := by
  apply Subtype.ext
  apply Finset.ext
  intro i
  have q := h (pulse i 1)
  rw [ev_pulse, ev_pulse] at q
  by_cases ha : i ∈ a.val <;> by_cases hb : i ∈ b.val <;> simp [ha, hb] at q ⊢

end Coordinates

theorem bit : ∀ t : B, t = 0 ∨ t = 1 := by decide +kernel

/-- An arrow between one-bit objects determines the target label. -/
theorem ss_label {a l : L I} {h : B → B} (e : Equivariance (ev a) (ev l) h) :
    l = a := by
  classical
  obtain ⟨u, hu⟩ := ev_hits_one a
  have affine : ∀ x, h x = h 0 + x * ev l u := by
    intro x
    rcases bit x with hx | hx
    · simp [hx]
    · simpa only [hx, hu, zero_add, one_mul] using e u 0
  have linear : ∀ v, ev l v = ev a v * ev l u := by
    intro v
    apply add_left_cancel (a := h 0)
    simpa only [zero_add, affine (ev a v)] using (e v 0).symm
  rcases bit (ev l u) with c | c
  · obtain ⟨w, hw⟩ := ev_hits_one l
    have bad := linear w
    simp [c, hw] at bad
  · apply ev_ext
    intro v
    simpa only [c, mul_one] using linear v

/-- An arrow into a one-bit object forces the target to be one of the three labels of the plane. The
    argument uses two vectors acting as elementary steps. -/
theorem ds_label {p : Plane I} {l : L I} {h : B × B → B}
    (e : Equivariance (obs p) (ev l) h) : l = p.a ∨ l = p.b ∨ l = p.c := by
  classical
  obtain ⟨u, ua, ub⟩ := p.onto 1 0
  obtain ⟨w, wa, wb⟩ := p.onto 0 1
  have stepA : ∀ y, h (1, y) = h (0, y) + ev l u := by
    intro y
    simpa [obs, ua, ub] using e u (0, y)
  have stepB : h (0, 1) = h (0, 0) + ev l w := by
    simpa [obs, wa, wb] using e w (0, 0)
  have affine : ∀ x y, h (x, y) = h (0, 0) + (x * ev l u + y * ev l w) := by
    intro x y
    rcases bit x with hx | hx <;> rcases bit y with hy | hy <;>
      simp [hx, hy, stepA, stepB, add_comm, add_left_comm]
  have linear : ∀ v, ev l v = ev p.a v * ev l u + ev p.b v * ev l w := by
    intro v
    apply add_left_cancel (a := h (0, 0))
    have hh := (e v 0).symm
    rw [zero_add] at hh
    exact hh.trans (affine _ _)
  rcases bit (ev l u) with a | a <;> rcases bit (ev l w) with b | b
  · obtain ⟨v, hv⟩ := ev_hits_one l
    have bad := linear v
    simp [a, b, hv] at bad
  · right
    left
    apply ev_ext
    intro v
    simpa [a, b] using linear v
  · left
    apply ev_ext
    intro v
    simpa [a, b] using linear v
  · right
    right
    apply ev_ext
    intro v
    rw [p.third]
    simpa [a, b] using linear v

variable {b : L I → B}

theorem ss_ok (P : D → Plane I) (b : L I → B) {a l : L I} {h : B → B}
    (e : Equivariance (ev a) (ev l) h) :
    Commutes ((translate P b).one a) ((translate P b).one l) h := by
  classical
  have al := ss_label e
  subst l
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr a.property
  intro x
  simpa [translate, ev_pulse, hi] using e (pulse i (b a)) x

theorem ds_ok (hb : Parity P b) {d : D} {l : L I} {h : B × B → B}
    (e : Equivariance (obs (P d)) (ev l) h) :
    Commutes ((translate P b).two d) ((translate P b).one l) h := by
  obtain ⟨v, ha, hc⟩ := (P d).onto (b (P d).a) (b (P d).b)
  have hl : ev l v = b l := by
    rcases ds_label e with r | r | r
    · exact r.symm ▸ ha
    · exact r.symm ▸ hc
    · rw [r, (P d).third, ha, hc, hb d]
  intro x
  simpa only [translate, obs, ha, hc, hl] using e v x

/-- For a two-bit target each component is checked. This covers all arrows between two-bit objects, even
    when two indices describe the same plane. -/
theorem to_natural (hb : Parity P b) : Natural P (translate P b) where
  ss _ _ _ e := ss_ok P b e
  sd a d h e x := by
    apply Prod.ext
    · exact ss_ok P b (a := a) (l := (P d).a) (h := fun y => (h y).1)
        (fun v y => congrArg Prod.fst (e v y)) x
    · exact ss_ok P b (a := a) (l := (P d).b) (h := fun y => (h y).2)
        (fun v y => congrArg Prod.snd (e v y)) x
  ds _ _ _ e := ds_ok hb e
  dd d k h e x := by
    apply Prod.ext
    · exact ds_ok hb (d := d) (l := (P k).a) (h := fun y => (h y).1)
        (fun v y => congrArg Prod.fst (e v y)) x
    · exact ds_ok hb (d := d) (l := (P k).b) (h := fun y => (h y).2)
        (fun v y => congrArg Prod.snd (e v y)) x

theorem natural_iff_translation_parity (P : D → Plane I) (F : Rule I D) :
    Natural P F ↔ F = translate P (readOff F) ∧ Parity P (readOff F) := by
  refine ⟨from_natural, fun ⟨s, t⟩ => ?_⟩
  exact s.symm ▸ to_natural t

def naturalEquiv (P : D → Plane I) :
    {F : Rule I D // Natural P F} ≃ {b : L I → B // Parity P b} where
  toFun F := ⟨readOff F.val, (from_natural F.property).2⟩
  invFun c := ⟨translate P c.val, to_natural c.property⟩
  left_inv F := Subtype.ext (from_natural F.property).1.symm
  right_inv c := Subtype.ext (read_translate P c.val)

theorem action_natural (P : D → Plane I) (v : V I) : Natural P (action P v) :=
  to_natural (fun d => (P d).third v)

/-- The reconstruction question on the full category of the chosen objects. -/
def Reconstructs (P : D → Plane I) : Prop :=
  ∀ F, Natural P F → ∃! v, action P v = F

def Complete (P : D → Plane I) : Prop :=
  ∀ c : L I → B, Parity P c → ∃ v, ∀ a, c a = ev a v

theorem criterion (P : D → Plane I) : Reconstructs P ↔ Complete P := by
  constructor
  · intro recov c ok
    obtain ⟨v, eq, _⟩ := recov _ (to_natural ok)
    have h := congrArg readOff eq
    simp only [action, read_translate] at h
    exact ⟨v, fun a => congrFun h.symm a⟩
  · intro full F hf
    obtain ⟨s, p⟩ := from_natural hf
    obtain ⟨v, hv⟩ := full _ p
    have r : action P v = F := (congrArg (translate P) (funext hv)).symm.trans s.symm
    exact ⟨v, r, fun w hw => action_injective P (hw.trans r.symm)⟩

/-- The bits of the elementary switches and one discrepancy for each two-bit object. -/
def report (P : D → Plane I) (c : L I → B) : V I × (D → B) :=
  (fun i => c (unitLabel i), fun d => c (P d).c - (c (P d).a + c (P d).b))

theorem report_injective (h : Complete P) : Function.Injective (report P) := by
  intro b c he
  have p : Parity P (b - c) := by
    intro d
    have same := congrFun (congrArg Prod.snd he) d
    change b (P d).c - (b (P d).a + b (P d).b) =
      c (P d).c - (c (P d).a + c (P d).b) at same
    simp only [Pi.sub_apply, sub_add_sub_comm]
    apply sub_eq_zero.mp
    rw [sub_sub_sub_comm, same, sub_self]
  obtain ⟨v, hv⟩ := h _ p
  have hz : v = 0 := by
    funext i
    have eq : b (unitLabel i) = c (unitLabel i) := congrFun (congrArg Prod.fst he) i
    have hi := hv (unitLabel i)
    simp only [Pi.sub_apply, eq, sub_self, ev_unit] at hi
    exact hi.symm
  subst v
  funext a
  exact sub_eq_zero.mp (by simpa [ev] using hv a)

open scoped Classical

theorem labels_card [Fintype I] : Fintype.card (L I) = 2 ^ Fintype.card I - 1 := by
  classical
  have h := Fintype.card_subtype_compl (fun s : Finset I => s = ∅)
  rw [Fintype.card_subtype_eq, Fintype.card_finset] at h
  exact h

theorem lower_bound [Fintype I] [Fintype D] (ok : Reconstructs P) :
    2 ^ Fintype.card I - 1 - Fintype.card I ≤ Fintype.card D := by
  classical
  have h := Fintype.card_le_of_injective (report P) (report_injective ((criterion P).mp ok))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun] at h
  simp only [B, labels_card, ZMod.card, ← pow_add] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

/-- Indices of the planes of the construction: one for each label with at least two elements. -/
abbrev Large (I : Type) := {a : L I // ¬ a.val.card = 1}

def asSingle (i : I) : {a : L I // a.val.card = 1} := ⟨unitLabel i, card_singleton i⟩

theorem singles_bijective : Function.Bijective (asSingle (I := I)) := by
  constructor
  · intro i j hh
    have e : ({i} : Finset I) = {j} := congrArg (fun z => z.val.val) hh
    exact singleton_inj.mp e
  · intro a
    obtain ⟨i, hi⟩ := card_eq_one.mp a.property
    exact ⟨i, Subtype.ext (Subtype.ext hi.symm)⟩

theorem upper_card [Fintype I] : Fintype.card (Large I) = 2 ^ Fintype.card I - 1 - Fintype.card I := by
  classical
  have h := Fintype.card_subtype_compl (fun a : L I => a.val.card = 1)
  rw [labels_card, ← Fintype.card_of_bijective (singles_bijective (I := I))] at h
  exact h

noncomputable def pick (d : Large I) : I :=
  (nonempty_iff_ne_empty.mpr d.val.property).choose

theorem pick_mem (d : Large I) : pick d ∈ d.val.val :=
  (nonempty_iff_ne_empty.mpr d.val.property).choose_spec

noncomputable def rest (d : Large I) : L I :=
  ⟨d.val.val.erase (pick d), by
    apply nonempty_iff_ne_empty.mp
    apply card_pos.mp
    rw [card_erase_of_mem (pick_mem d)]
    have h := card_pos.mpr (nonempty_iff_ne_empty.mpr d.val.property)
    have h' := d.property
    omega⟩

/-- Split off one switch and keep the rest. Both blocks are nonempty. -/
noncomputable def design (d : Large I) : Plane I where
  a := unitLabel (pick d)
  b := rest d
  c := d.val
  third v := by
    rw [ev_unit]
    exact (add_sum_erase d.val.val v (pick_mem d)).symm
  onto x y := by
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr (rest d).property
    have ne : j ≠ pick d := (mem_erase.mp hj).1
    have out : pick d ∉ (rest d).val := notMem_erase _ _
    refine ⟨pulse (pick d) x + pulse j y, ?_, ?_⟩
    · simp [ev_unit, pulse, ne.symm]
    · rw [ev_add, ev_pulse, ev_pulse]
      simp [out, hj]

theorem design_complete : Complete (design (I := I)) := by
  intro b ok
  let v : V I := fun i => b (unitLabel i)
  refine ⟨v, ?_⟩
  suffices all : ∀ s : Finset I, ∀ h : s ≠ ∅, b ⟨s,h⟩ = ev ⟨s,h⟩ v from
    fun a => all a.val a.property
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro h
    by_cases small : s.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp small
      exact (ev_unit i v).symm
    · let d : Large I := ⟨⟨s, h⟩, small⟩
      have sub : (rest d).val ⊂ s := erase_ssubset (pick_mem d)
      change b (design d).c = ev (design d).c v
      rw [ok d, (design d).third]
      exact congrArg₂ (· + ·) (ev_unit (pick d) v).symm (ih _ sub (rest d).property)

theorem upper_bound : Reconstructs (design (I := I)) :=
  (criterion _).mpr design_complete

/-- Exact minimum. The two-bit objects are indexed and may even repeat. -/
theorem minimum [Fintype I] :
    (∀ (E : Type) [Fintype E] (Q : E → Plane I), Reconstructs Q →
      2 ^ Fintype.card I - 1 - Fintype.card I ≤ Fintype.card E) ∧
    (∃ (E : Type) (fe : Fintype E) (Q : E → Plane I),
      Reconstructs Q ∧ @Fintype.card E fe = 2 ^ Fintype.card I - 1 - Fintype.card I) := by
  exact ⟨fun _ _ _ h => lower_bound h,
    Large I, inferInstance, design, upper_bound, upper_card⟩

def Covered (P : D → Plane I) : Prop :=
  ∀ l, ∃ d, (P d).a = l ∨ (P d).b = l ∨ (P d).c = l

/-- The single free bit of an isolated label gives a rule that is not an action. The hypothesis of at
    least two switches is essential here. -/
theorem coverage [Nontrivial I] (ok : Reconstructs P) : Covered P := by
  intro l
  by_contra miss
  let c : L I → B := fun a => if a = l then 1 else 0
  have good : Parity P c := by
    intro d
    have a : (P d).a ≠ l := fun e => miss ⟨d, Or.inl e⟩
    have b : (P d).b ≠ l := fun e => miss ⟨d, Or.inr (Or.inl e)⟩
    have k : (P d).c ≠ l := fun e => miss ⟨d, Or.inr (Or.inr e)⟩
    simp [c, a, b, k]
  obtain ⟨v, hv⟩ := (criterion P).mp ok c good
  have singles (i : I) : v i = c (unitLabel i) := (ev_unit _ _).symm.trans (hv _).symm
  by_cases h : ∃ i, unitLabel i = l
  · obtain ⟨i, rfl⟩ := h
    obtain ⟨j, ne⟩ := exists_ne i
    let a : L I := ⟨{i, j}, by simp⟩
    have diff : a ≠ unitLabel i := by
      intro e
      have m : j ∈ a.val := by simp [a]
      rw [e] at m
      exact ne (mem_singleton.mp m)
    have diff' : unitLabel j ≠ unitLabel i := fun e =>
      ne (singleton_inj.mp (congrArg Subtype.val e))
    have vi : v i = 1 := by simp only [singles i, c, ite_true]
    have vj : v j = 0 := by simp [singles j, c, diff']
    have pair : ev a v = 1 := by simp [ev, a, ne.symm, vi, vj]
    have eq := hv a
    simp [c, diff, pair] at eq
  · have zero : v = 0 := by
      funext i
      have ne : unitLabel i ≠ l := fun e => h ⟨i,e⟩
      simp [singles i, c, ne]
    have eq := hv l
    simp [c, zero, ev] at eq

theorem two_only_singles (P : Empty → Plane (Fin 2)) : ¬ Reconstructs P := by
  intro h
  have := lower_bound h
  simp at this

theorem three_at_least_four [Fintype D] (P : D → Plane (Fin 3)) (ok : Reconstructs P) :
    4 ≤ Fintype.card D := by
  simpa using lower_bound ok

/-- The count does not depend on the enumeration chosen for the labels. -/
theorem upper_card_any [Fintype I] (t : Fintype (Large I)) :
    @Fintype.card (Large I) t = 2 ^ Fintype.card I - 1 - Fintype.card I :=
  (@Fintype.card_congr _ _ t (Subtype.fintype (fun a : L I => ¬a.val.card = 1))
    (Equiv.refl _)).trans (upper_card (I := I))

theorem design_sizes :
    Fintype.card (Large (Fin 2)) = 1 ∧ Fintype.card (Large (Fin 3)) = 4 ∧
    Fintype.card (Large (Fin 4)) = 11 := by
  rw [upper_card_any, upper_card_any, upper_card_any]
  simp only [Fintype.card_fin]
  decide +kernel

end Reconstruccion
