/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.EnsayosObservacion.Mitades
public import Formalizations.EnsayosObservacion.PoliticasEfectivas
public import Mathlib.Computability.Halting

/-!
# Two different ways of being unable to compute the answer

Two questions on the natural numbers are built. In the first, the values are computable and there is
local constancy at every origin, but there is no computable modulus. In the second, the modulus is
given and the values are not computable. Both are solved by general policies. The second has exactly
the same sufficient prefixes as the parity of the position of the first zero, which is computable.
The halting problem of Mathlib for partial recursive functions is used. The stage of `evaln` is an
abstract budget of evaluation. The complexity index does not measure physical time.

## Main results

* `tag_computable`: counting the final ones of the binary expansion is computable.
* `flag_continuous`: any schedule with at most one event per index gives local constancy.
* `event_bound`: a modulus at the centre bounds the stage of the event.
* `undecidable`: diagonal halting is undecidable, by reduction from input zero.
* `first_example`, `second_example`: the two conditions of effective policies are independent.
* `separation`: in both questions general policies are separated from computable ones.
* `same_requirements`: two questions of different computability have the same sufficient prefixes.
-/

@[expose] public section

namespace ModuloLocal

open Mitades PoliticasEfectivas Computable

variable {n m s t e : ℕ}

theorem center (e : ℕ) : ones e + 1 = 2^e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [ones,Nat.pow_succ]
    omega

theorem small (e : ℕ) : ones e < 2^(e+1) := by
  have := center e
  rw [Nat.pow_succ]
  omega

theorem tag : firstZero n = e ↔ Same e n (ones e) := by
  induction e generalizing n with
  | zero =>
    rw [base,ones,firstZero]
    by_cases h : n%2 = 0 <;> simp [h]
  | succ e ih =>
    rw [ones,Mitades.split,firstZero]
    have a : (2 * ones e + 1)%2 = 1 := by omega
    have b : (2 * ones e + 1)/2 = ones e := by omega
    rw [a,b,← ih]
    by_cases h : n%2 = 0
    · simp [h]
    · have h' : n%2 = 1 := by omega
      simp [h']

theorem tag_stable (h : Same (firstZero n) n m) : firstZero m = firstZero n :=
  tag.mpr (Nat.ModEq.trans (Nat.ModEq.symm h) (tag.mp rfl))

theorem center_computable : Computable ones := by
  refine (Primrec.nat_sub.to_comp.comp pow_two (Computable.const 1)).of_eq ?_
  intro e
  have := center e
  omega

theorem tag_computable : Computable firstZero := by
    have f : Computable (fun z : ℕ × ℕ => z.1 % 2^(z.2+1)) :=
      Primrec.nat_mod.to_comp.comp fst
        (pow_two.comp (Primrec.nat_add.to_comp.comp snd (const 1)))
    have eq : PrimrecRel (@Eq ℕ) := Primrec.eq
    have hit := eq.decide.to_comp.comp f (center_computable.comp snd)
    refine (Partrec.rfind hit.to₂.partrec₂).of_eq_tot ?_
    intro x
    have p (j : ℕ) : x % 2^(j+1) = ones j ↔ firstZero x = j := by
      rw [tag]
      unfold Same Nat.ModEq
      rw [Nat.mod_eq_of_lt (small j)]
    apply Nat.mem_rfind.mpr
    constructor
    · simp [p]
    · intro j lt
      have ne : firstZero x ≠ j := Nat.ne_of_gt lt
      simp [p,ne]

/-- The high part after reading the final ones and the first zero. -/
def tail (n : ℕ) := n / 2^(firstZero n + 1)

/-- For `a > 0`, the index of the least significant bit equal to one. At zero a conventional value
is taken, never used by the rule. -/
def order (a : ℕ) := firstZero (a-1)

theorem tail_computable : Computable tail :=
  Primrec.nat_div.to_comp.comp Computable.id
    (pow_two.comp (Primrec.nat_add.to_comp.comp tag_computable (Computable.const 1)))

theorem order_computable : Computable order :=
  tag_computable.comp (Primrec.nat_sub.to_comp.comp Computable.id (Computable.const 1))

theorem decomposition (n : ℕ) :
    n = ones (firstZero n) + 2^(firstZero n + 1) * tail n := by
  have eq : Same (firstZero n) n (ones (firstZero n)) := tag.mp rfl
  unfold Same Nat.ModEq at eq
  rw [Nat.mod_eq_of_lt (small _)] at eq
  have d := Nat.mod_add_div n (2^(firstZero n+1))
  rw [eq] at d
  exact d.symm

theorem coordinates (e q : ℕ) :
    let n := ones e + 2^(e+1)*q
    firstZero n = e ∧ tail n = q := by
  intro n
  have h : firstZero n = e := tag.mpr (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _))
  refine ⟨h,?_⟩
  have hp : 0 < 2^(e+1) := Nat.pow_pos (by decide)
  rw [tail,h]
  unfold n
  rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (small e),zero_add]

theorem center_tail : tail (ones e) = 0 := by
  rw [tail,ones_count,Nat.div_eq_of_lt (small _)]

theorem order_eq (h : n ≠ 0) : order n = s ↔ Same s n (2^s) := by
  rw [order,tag]
  constructor
  · intro u
    have v := Nat.ModEq.add_right 1 u
    rw [center,show n-1+1=n by omega] at v
    exact v
  · intro u
    apply Nat.ModEq.add_right_cancel' 1
    rw [center,show n-1+1=n by omega]
    exact u

theorem order_power (s : ℕ) : order (2^s) = s :=
  (order_eq (ne_of_gt (show 0 < (2:ℕ)^s from Nat.pow_pos (by decide)))).mpr (Nat.ModEq.refl _)

theorem nonzero_at (u : Same s m (2^s)) : m ≠ 0 := by
  rintro rfl
  have p : 0 < 2^s := Nat.pow_pos (by decide)
  have lt : 2^s < 2^(s+1) := by rw [Nat.pow_succ]; omega
  unfold Same Nat.ModEq at u
  rw [Nat.zero_mod,Nat.mod_eq_of_lt lt] at u
  omega

theorem order_stable (h : n ≠ 0) (u : Same (order n) n m) :
    m ≠ 0 ∧ order m = order n := by
  have e := Nat.ModEq.trans (Nat.ModEq.symm u) ((order_eq h).mp rfl)
  have k := nonzero_at e
  exact ⟨k,(order_eq k).mpr e⟩

theorem more_bits (h : Same (firstZero n + 1 + s) n m) :
    firstZero m = firstZero n ∧ Same s (tail n) (tail m) := by
  have eq := tag_stable (smaller h (by omega))
  refine ⟨eq,?_⟩
  unfold Same Nat.ModEq at h ⊢
  rw [Nat.add_assoc (firstZero n + 1),Nat.pow_add] at h
  have q := congrArg (fun x => x / 2^(firstZero n + 1)) h
  rw [tail,tail,eq]
  simpa only [Nat.mod_mul_right_div_self] using q

/-- The only point needed in the reduction besides the centre. -/
def test (e s : ℕ) := ones e + 2^(e+1+s)

theorem coordinates_test (e s : ℕ) :
    firstZero (test e s) = e ∧ tail (test e s) = 2^s := by
  rw [test,Nat.pow_add]
  exact coordinates e (2^s)

theorem near (e s : ℕ) : Same s (ones e) (test e s) := by
  have h := neighbour (e+s) (ones e)
  unfold test
  rw [show e+1+s=e+s+1 by omega]
  exact smaller h (by omega)

/-- An event with at most one instant per label. The independence condition on the centres does
not presuppose machines. -/
def UniqueEvent (E : ℕ → ℕ → Bool) : Prop :=
  ∀ e s t, E e s = true → E e t = true → s = t

def flag (E : ℕ → ℕ → Bool) (n : ℕ) : Bool :=
  if tail n = 0 then false else E (firstZero n) (order (tail n))

theorem flag_computable {E : ℕ → ℕ → Bool} (h : Computable₂ E) :
    Computable (flag E) :=
  choose_eq tail_computable (Computable.const 0) (Computable.const false)
    (h.comp tag_computable (order_computable.comp tail_computable))

variable {E : ℕ → ℕ → Bool}

/-- Away from the centre, the label and the first one of the high part are fixed by that prefix. -/
theorem off_center (E : ℕ → ℕ → Bool) (h : tail n ≠ 0) :
    Stable (flag E) (firstZero n + 1 + order (tail n)) n := by
  intro m u
  obtain ⟨eq,same⟩ := more_bits u
  obtain ⟨nz,v⟩ := order_stable h same
  rw [flag,flag,ite_eq_right h,ite_eq_right nz,eq,v]

theorem silent (h : tail n = 0) (never : ∀ s, E (firstZero n) s ≠ true) :
    Stable (flag E) (firstZero n) n := by
  intro m u
  rw [flag,flag,ite_eq_left h,tag_stable u]
  have z : E (firstZero n) (order (tail m)) = false := Bool.eq_false_iff.mpr (never _)
  rw [z]
  simp

/-- When there is an event at `s`, it is excluded by also observing the bit of index `s` in the
zero high part of the centre. -/
theorem after_event (uniq : UniqueEvent E) (h : tail n = 0)
    (yes : E (firstZero n) s = true) :
    Stable (flag E) (firstZero n + 1 + s) n := by
  intro m u
  obtain ⟨eq,same⟩ := more_bits u
  rw [flag,flag,ite_eq_left h,eq]
  by_cases z : tail m = 0
  · rw [ite_eq_left z]
  rw [ite_eq_right z]
  symm
  apply Bool.eq_false_iff.mpr
  intro present
  have v := uniq _ _ _ present yes
  have t := (order_eq z).mp v
  exact nonzero_at (Nat.ModEq.trans same t) h

theorem flag_continuous (uniq : UniqueEvent E) (n : ℕ) :
    ∃ k, Stable (flag E) k n := by
  by_cases h : tail n = 0
  · by_cases occurs : ∃ s, E (firstZero n) s = true
    · obtain ⟨s,v⟩ := occurs
      exact ⟨_,after_event uniq h v⟩
    exact ⟨_,silent h (fun s es => occurs ⟨s,es⟩)⟩
  exact ⟨_,off_center E h⟩

theorem flag_at (E : ℕ → ℕ → Bool) (e s : ℕ) :
    flag E (ones e) = false ∧ flag E (test e s) = E e s := by
  obtain ⟨a,b⟩ := coordinates_test e s
  simp [flag,center_tail,a,b,order_power]

/-- It matters that the budget is queried at the centre, which does not depend on the instant
sought. -/
theorem event_bound (h : Stable (flag E) t (ones e)) (yes : E e s = true) :
    s < t := by
  by_contra q
  have u := h _ (smaller (near e s) (Nat.le_of_not_gt q))
  rw [(flag_at E e s).1,(flag_at E e s).2,yes] at u
  cases u

theorem computable_bound (h : HasModulus (flag E)) :
    ∃ b : ℕ → ℕ, Computable b ∧ ∀ e s, E e s = true → s < b e := by
  obtain ⟨m,cm,g⟩ := h
  exact ⟨_,cm.comp center_computable,fun e _ => event_bound (g (ones e))⟩

/-- In the opposite direction, the values of an arbitrary function can be hidden in the labels
without making the computation of the modulus harder. -/
def label (q : ℕ → Bool) (n : ℕ) : Bool := q (firstZero n)

theorem label_modulus (q : ℕ → Bool) : HasModulus (label q) := by
  exact ⟨_,tag_computable,fun _ _ h => congrArg q (tag_stable h).symm⟩

theorem label_computable (q : ℕ → Bool) : Computable (label q) ↔ Computable q := by
  constructor
  · intro h
    exact (h.comp center_computable).of_eq (fun n => by simp [label,ones_count])
  · exact fun h => h.comp tag_computable

section Halting
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln evaln_complete evaln_mono primrec_evaln primrec₂_comp)
open Denumerable (ofNat ofNat_encode)
open Encodable (encode)

/-- `K` is the diagonal of the codes of partial recursive functions, for the fixed enumeration of
Mathlib. -/
def K (e : ℕ) := (eval (ofNat Code e) e).Dom

/-- The code inserts zero as a fixed argument, even though it receives its own index. This reduces
to the fixed-input question of Mathlib. -/
def fixed (c : Code) := encode (Code.comp c Code.zero)

theorem fixed_computable : Computable fixed :=
  Computable.encode.comp (primrec₂_comp.to_comp.comp Computable.id (Computable.const _))

theorem fixed_iff (c : Code) : K (fixed c) ↔ (eval c 0).Dom := by
  rw [K,fixed,ofNat_encode]
  rw [eval,eval]
  exact iff_of_eq (congrArg Part.Dom (Part.bind_some 0 (fun y => eval c y)))

theorem undecidable : ¬ ComputablePred K := by
  classical
  intro h
  apply ComputablePred.halting_problem 0
  apply computablePred_iff_computable_decide.mpr
  refine (h.decide.comp fixed_computable).of_eq ?_
  intro c
  simp only [fixed_iff]

/-- `t` is the budget of the bounded evaluation of Mathlib. It counts neither the physical cycles
of a machine nor the steps of the box. -/
def seen (e t : ℕ) : Bool := (evaln t (ofNat Code e) e).isSome

theorem seen_computable : Computable₂ seen := by
  have g : Computable (fun z : ℕ × ℕ => (z.2,ofNat Code z.1)) :=
    Computable.snd.pair ((Computable.ofNat Code).comp Computable.fst)
  exact (Primrec.option_isSome.to_comp.comp
    (primrec_evaln.to_comp.comp (g.pair Computable.fst))).to₂

theorem visible (e t : ℕ) :
    seen e t = true ↔ ∃ x, x ∈ evaln t (ofNat Code e) e :=
  Option.isSome_iff_exists

theorem stays (h : seen e s = true) (le : s ≤ t) : seen e t = true := by
  obtain ⟨x,hx⟩ := (visible e s).mp h
  exact (visible e t).mpr ⟨x,evaln_mono le hx⟩

theorem halt_iff (e : ℕ) : K e ↔ ∃ s, seen e s = true := by
  unfold K
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨s,hx⟩ := evaln_complete.mp h
    exact ⟨s,(visible e s).mpr ⟨x,hx⟩⟩
  · rintro ⟨s,h⟩
    obtain ⟨x,hx⟩ := (visible e s).mp h
    exact ⟨x,evaln_complete.mpr ⟨s,hx⟩⟩

def event (e : ℕ) (s : ℕ) : Bool :=
  if s = 0 then seen e 0 else if seen e (s-1) = true then false else seen e s

theorem event_computable : Computable₂ event := by
  have a : Computable (fun z : ℕ × ℕ => seen z.1 0) :=
    seen_computable.comp Computable.fst (Computable.const 0)
  have last : Computable (fun z : ℕ × ℕ => seen z.1 (z.2-1)) :=
    seen_computable.comp Computable.fst
      (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 1))
  have g := last.cond (Computable.const false)
    (seen_computable.comp Computable.fst Computable.snd)
  have h := choose_eq Computable.snd (Computable.const 0) a g
  change Computable (fun z : ℕ × ℕ => event z.1 z.2)
  refine h.of_eq ?_
  intro z
  cases eq : seen z.1 (z.2-1) <;> simp [eq,event]

theorem onset (e s : ℕ) :
    event e s = true ↔ seen e s = true ∧ ∀ t < s, seen e t ≠ true := by
  cases s with
  | zero => simp [event]
  | succ k =>
    have prev : (∀ t < k+1, seen e t ≠ true) ↔ seen e k ≠ true := by
      exact ⟨fun h => h _ (Nat.lt_succ_self _),
        fun h _ lt eq => h (stays eq (Nat.le_of_lt_succ lt))⟩
    rw [prev]
    cases eq : seen e k <;> simp [event,eq]

theorem event_unique : UniqueEvent event := by
  intro e s t a b
  obtain ⟨hs,small⟩ := (onset e s).mp a
  obtain ⟨ht,early⟩ := (onset e t).mp b
  exact le_antisymm (le_of_not_gt fun lt => small t lt ht)
    (le_of_not_gt fun lt => early s lt hs)

theorem occurs (e : ℕ) : K e ↔ ∃ s, event e s = true := by
  rw [halt_iff]
  constructor
  · intro h
    exact ⟨Nat.find h,(onset _ _).mpr ⟨Nat.find_spec h,fun _ lt => Nat.find_min h lt⟩⟩
  · rintro ⟨s,a⟩
    exact ⟨s,((onset e s).mp a).1⟩

theorem no_bound :
    ¬ ∃ b : ℕ → ℕ, Computable b ∧ ∀ e s, event e s = true → s < b e := by
  classical
  rintro ⟨b,hb,bd⟩
  apply undecidable
  apply computablePred_iff_computable_decide.mpr
  refine (seen_computable.comp Computable.id hb).of_eq ?_
  intro e
  have he : K e ↔ seen e (b e) = true := by
    constructor
    · intro k
      obtain ⟨s,f⟩ := (occurs e).mp k
      exact stays ((onset e s).mp f).1 (bd _ _ f).le
    · intro z
      exact (halt_iff e).mpr ⟨_,z⟩
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,he,id_eq])

theorem first_example :
    Computable (flag event) ∧ (∀ n, ∃ t, Stable (flag event) t n) ∧
    ¬ HasModulus (flag event) := by
  exact ⟨flag_computable event_computable,flag_continuous event_unique,
    fun h => no_bound (computable_bound h)⟩

/-- The second question is deliberately not effective. -/
noncomputable def answer (e : ℕ) : Bool :=
  open scoped Classical in decide (K e)

theorem second_example :
    HasModulus (label answer) ∧ ¬ Computable (label answer) := by
  refine ⟨label_modulus _,?_⟩
  intro h
  classical
  exact undecidable (computablePred_iff_computable_decide.mpr
    ((label_computable answer).mp h))

theorem separation :
    (∃ (M : Type) (p : Policy Bool M), Solves p (flag event)) ∧
    (∃ (M : Type) (p : Policy Bool M), Solves p (label answer)) ∧
    ¬ Solvable (flag event) ∧ ¬ Solvable (label answer) := by
  obtain ⟨m,_,h⟩ := second_example.1
  exact ⟨(Mitades.criterion _).mpr first_example.2.1,
    (Mitades.criterion _).mpr (fun n => ⟨m n,h n⟩),
    fun s => first_example.2.2 (necessity s).2,
    fun s => second_example.2 (necessity s).1⟩

end Halting

/-- A constant tail leaves only a finite table. -/
theorem eventually_computable {q : ℕ → Bool} (k : ℕ) (b : Bool)
    (tail_constant : ∀ i ≥ k, q i = b) : Computable q := by
  induction k generalizing q with
  | zero =>
    exact (Computable.const b).of_eq (fun i => (tail_constant i (Nat.zero_le i)).symm)
  | succ k ih =>
    let g (i : ℕ) := if i = k then b else q i
    have hg : Computable g := by
      apply ih
      intro i in_tail
      by_cases eq : i = k
      · simp [g,eq]
      · simp [g,eq,tail_constant i (by omega)]
    have r := choose_eq Computable.id (Computable.const k) (Computable.const (q k)) hg
    refine r.of_eq ?_
    intro i
    by_cases e : i = k <;> simp [g,e]

theorem long_tags {i j k : ℕ} (a : k < i) (b : k < j) : Same k (ones i) (ones j) := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [center,center]
  exact Nat.ModEq.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow _ a))
    (Nat.ModEq.symm (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow _ b)))

/-- If the label encodes a non-computable answer, the acquisition of bits cannot stop before the
label is found. -/
theorem label_sharp {q : ℕ → Bool} (h : ¬ Computable q) (n k : ℕ) :
    Stable (label q) k n ↔ firstZero n ≤ k := by
  constructor
  · intro stable
    by_contra v
    have lt := lt_of_not_ge v
    apply h
    apply eventually_computable (k+1) (label q n)
    intro i a
    have same : Same k n (ones (firstZero n)) := smaller (tag.mp rfl) lt.le
    have u := stable (ones i) (Nat.ModEq.trans same (long_tags lt a))
    simpa only [label,ones_count] using u.symm
  · intro le
    exact fun _ u => congrArg q (tag_stable (smaller u le)).symm

theorem concrete : Solvable question := by
  apply (characterization _).mpr
  refine ⟨?_,⟨firstZero,tag_computable,fun n => (sharp _ _).mpr le_rfl⟩⟩
  refine (parity_computable.comp tag_computable).of_eq ?_
  intro n
  exact Bool.eq_iff_iff.mpr (by simp only [parity,decide_eq_true_eq,question,mark_odd])

theorem same_requirements :
    (∀ n k, Stable (label answer) k n ↔ Stable question k n) ∧
    Solvable question ∧ ¬ Solvable (label answer) := by
  have undec : ¬ Computable answer :=
    fun h => second_example.2 ((label_computable _).mpr h)
  exact ⟨fun n k => (label_sharp undec n k).trans (sharp k n).symm,
    concrete,separation.2.2.2⟩

end ModuloLocal
