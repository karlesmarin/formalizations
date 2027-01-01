/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.Ring.Basic

/-!
# What can be learnt from parity, successor and halving

The origin is a natural number with no bound known in advance. The signals include the initial
parity and the parity after each command. The box can be reset to the same origin, with a new budget
of halvings for each trial. A deterministic policy uses an arbitrary memory and total functions of
that memory and the bit. It must stop with the exact answer on every natural number. The general
criterion does not require the policy to be computable. An explicit two-state policy is also given.

## Main results

* `experiment`: with `k` halvings per trial, two origins give the same responses to all commands
  exactly when they agree modulo `2 ^ (k + 1)`.
* `optimal`: which budgets per origin can be met.
* `criterion`: a total policy exists exactly for locally constant questions.
* `singleton_impossible`: every pair of origins is separable, but no single number is recognized.
* `sharp`: the first zero needs exactly its position in halvings, counting from zero.
* `unbounded`: the parity of the position of the first zero has no uniform bound.
* `memory_needed`: one memory state is not enough for this question. Two are.
-/

@[expose] public section

namespace Mitades

variable {n m k j x y : ℕ}

inductive Move where
  | more
  | half
  | reset
deriving DecidableEq, Repr

open Move

/-- The first argument is the hidden origin. -/
def step (n x : ℕ) : Move → ℕ
  | more => x + 1
  | half => x / 2
  | reset => n

/-- The signals include the one before the first command. -/
def signals (n : ℕ) : ℕ → List Move → List ℕ
  | x, [] => [x % 2]
  | x, a :: w => (x % 2) :: signals n (step n x a) w

/-- `j` halvings remain before the next reset. Each reset restores `k`.
Successor steps are free in this budget. -/
def Fits (k : ℕ) : ℕ → List Move → Prop
  | _, [] => True
  | j, more :: w => Fits k j w
  | j, half :: w => ∃ t, j = t+1 ∧ Fits k t w
  | _, reset :: w => Fits k k w

def Same (k n m : ℕ) : Prop := n ≡ m [MOD 2^(k+1)]

theorem smaller (h : Same k n m) (l : j ≤ k) : Same j n m :=
  Nat.ModEq.of_dvd (Nat.pow_dvd_pow _ (Nat.succ_le_succ l)) h

theorem base : Same 0 n m ↔ n%2 = m%2 := by simp [Same,Nat.ModEq]

theorem now (h : Same k n m) : n%2 = m%2 := base.mp (smaller h (Nat.zero_le _))

theorem succ_same (h : Same k n m) : Same k (n+1) (m+1) :=
  Nat.ModEq.add_right _ h

theorem split : Same (k+1) n m ↔ n%2 = m%2 ∧ Same k (n/2) (m/2) := by
  constructor
  · intro h
    refine ⟨now h,?_⟩
    unfold Same Nat.ModEq at h ⊢
    rw [Nat.pow_succ' (n:=k+1)] at h
    have d := congrArg (fun t => t / 2) h
    simpa only [Nat.mod_mul_right_div_self] using d
  · rintro ⟨e,h⟩
    unfold Same Nat.ModEq at h ⊢
    rw [Nat.pow_succ' (n:=k+1),Nat.mod_mul,Nat.mod_mul,e,h]

theorem feasible (w : List Move) (l : w.length ≤ k) (p : w.length ≤ j) :
    Fits k j w := by
  induction w generalizing j with
  | nil => exact True.intro
  | cons a w ih =>
    rw [List.length_cons] at l p
    cases a with
    | more => exact ih (by omega) (by omega)
    | reset => exact ih (by omega) (by omega)
    | half =>
      cases j with
      | zero => omega
      | succ t => exact ⟨t,rfl,ih (by omega) (by omega)⟩

theorem shadow {w : List Move} (ok : Fits k j w) (ini : Same k n m) (h : Same j x y) :
    signals n x w = signals m y w := by
  induction w generalizing j x y with
  | nil => simp only [signals, now h]
  | cons a w ih =>
    rw [signals, signals, now h]
    congr 1
    cases a with
    | more => exact ih ok (succ_same h)
    | reset => exact ih ok ini
    | half =>
      obtain ⟨t,rfl,u⟩ := ok
      exact ih u (split.mp h).2

def halves (j : ℕ) := List.replicate j Move.half

theorem halves_succ (j : ℕ) : halves (j+1) = half :: halves j :=
  List.replicate_succ

theorem halves_fit (k : ℕ) (l : x ≤ j) : Fits k j (halves x) := by
  induction x generalizing j with
  | zero => exact True.intro
  | succ x ih =>
    cases j with
    | zero => omega
    | succ t =>
      rw [halves_succ]
      exact ⟨t,rfl,ih (Nat.le_of_succ_le_succ l)⟩

theorem read_halves (n m x y k : ℕ) :
    signals n x (halves k) = signals m y (halves k) ↔ Same k x y := by
  induction k generalizing x y with
  | zero => simp [halves,signals,base]
  | succ k ih => simp only [halves_succ,signals,List.cons.injEq,step,ih,split]

theorem experiment (k n m : ℕ) :
    (∀ w, Fits k k w → signals n n w = signals m m w) ↔ Same k n m :=
  ⟨fun h => (read_halves _ _ _ _ _).mp (h _ (halves_fit k le_rfl)),
    fun h _ hw => shadow hw h h⟩

theorem apart (hne : n ≠ m) : ∃ k, signals n n (halves k) ≠ signals m m (halves k) := by
  let bound := max n m + 1
  have large : bound < 2 ^ bound := Nat.lt_two_pow_self
  have ln : n < 2 ^ (max n m + 1) := lt_trans (Nat.lt_succ_of_le (le_max_left n m)) large
  have lm : m < 2 ^ (max n m + 1) := lt_trans (Nat.lt_succ_of_le (le_max_right n m)) large
  refine ⟨max n m,fun e => hne ?_⟩
  have close := (read_halves _ _ _ _ _).mp e
  simpa only [Same,Nat.ModEq,Nat.mod_eq_of_lt ln,Nat.mod_eq_of_lt lm] using close

theorem neighbour (k n : ℕ) : Same k n (n + 2^(k+1)) := by
  simp [Same, Nat.ModEq]

/-- Any function of the own state and the present bit is allowed. Data arrive only through that
bit. An internal step does not count as an operation on the box. -/
structure Policy (A M : Type) where
  start : M
  act : M → ℕ → A ⊕ (Move × M)

variable {A M : Type} {p : Policy A M} {s : M} {a b : A} {w v : List Move}

/-- Stop exactly after the given word. -/
def Ends (p : Policy A M) (n : ℕ) (a : A) : M → ℕ → List Move → Prop
  | s,x,[] => p.act s (x%2) = .inl a
  | s,x,u::w => ∃ t, p.act s (x%2) = .inr (u,t) ∧ Ends p n a t (step n x u) w

theorem deterministic (h : Ends p n a s x w) (g : Ends p n b s x v) :
    w = v ∧ a = b := by
  induction w generalizing s x v with
  | nil =>
    rw [Ends] at h
    cases v with
    | nil =>
      rw [Ends] at g
      exact ⟨rfl,Sum.inl.inj (h.symm.trans g)⟩
    | cons l v =>
      obtain ⟨t,ht,_⟩ := g
      cases h.symm.trans ht
  | cons u w ih =>
    obtain ⟨t,ht,tail⟩ := h
    cases v with
    | nil =>
      rw [Ends] at g
      cases g.symm.trans ht
    | cons l v =>
      obtain ⟨r,hr,right⟩ := g
      have e : (u,t) = (l,r) := Sum.inr.inj (ht.symm.trans hr)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨iw,ia⟩ := ih tail right
      exact ⟨by rw [iw],ia⟩

theorem replay (h : Ends p n a s x w) (e : signals n x w = signals m y w) :
    Ends p m a s y w := by
  induction w generalizing s x y with
  | nil =>
    simp only [signals,List.cons.injEq,and_true] at e
    simpa only [Ends, e] using h
  | cons u w ih =>
    obtain ⟨t,ht,left⟩ := h
    rw [signals,signals,List.cons.injEq] at e
    exact ⟨t,by rw [← e.1]; exact ht,ih left e.2⟩

def Solves (p : Policy A M) (Q : ℕ → A) : Prop :=
  ∀ n, ∃ w, Ends p n (Q n) p.start n w

def Stable (Q : ℕ → A) (k n : ℕ) : Prop := ∀ m, Same k n m → Q n = Q m

variable {Q : ℕ → A}

theorem stable_more (h : Stable Q j n) (l : j ≤ k) : Stable Q k n :=
  fun _ e => h _ (smaller e l)

theorem local_bound (correct : Solves p Q)
    (h : Ends p n (Q n) p.start n w) (fit : Fits k k w) : Stable Q k n := by
  intro m same
  obtain ⟨v,hv⟩ := correct m
  exact (deterministic (replay h (shadow fit same same)) hv).2

theorem necessary (correct : Solves p Q) (n : ℕ) : ∃ k, Stable Q k n := by
  obtain ⟨w,hw⟩ := correct n
  exact ⟨w.length,local_bound correct hw (feasible w le_rfl le_rfl)⟩

theorem stable_iff (e : Same k n m) : Stable Q k n ↔ Stable Q k m := by
  unfold Same at e
  constructor
  · intro h t s
    exact (h m e).symm.trans (h t (Nat.ModEq.trans e s))
  · intro h t s
    exact (h n (Nat.ModEq.symm e)).symm.trans (h t (Nat.ModEq.trans (Nat.ModEq.symm e) s))

open scoped Classical

/-- External memory of a reader that only asks for halvings. It carries the number of bits read
and the remainder they determine, least significant first. The test of constancy on a class need not
be computable. -/
noncomputable def reader (Q : ℕ → A) : Policy A (ℕ × ℕ) where
  start := (0,0)
  act s bit :=
    let r := s.2 + 2^s.1 * bit
    if Stable Q s.1 r then .inl (Q r) else .inr (half,(s.1+1,r))

def prior (n i : ℕ) := (i,n % 2^i)

theorem reader_step (Q : ℕ → A) (n i : ℕ) :
    (reader Q).act (prior n i) (n / 2^i % 2) =
    if Stable Q i n then .inl (Q n) else .inr (half, prior n (i+1)) := by
  let r := n % (2^i*2)
  have e : Same i r n := by
    unfold Same
    rw [Nat.pow_succ]
    exact Nat.mod_modEq _ _
  change (if Stable Q i (n % 2^i + 2^i * (n / 2^i % 2)) then
          Sum.inl (Q (n % 2^i + 2^i * (n / 2^i % 2))) else
          Sum.inr (half,i+1,(n % 2^i + 2^i * (n / 2^i % 2)))) = _
  rw [← Nat.mod_mul]
  have same : Stable Q i r ↔ Stable Q i n := stable_iff e
  by_cases v : Stable Q i n
  · have u := same.mpr v
    have eq := u n e
    rw [ite_eq_left u,ite_eq_left v,eq]
  · have u := mt same.mp v
    rw [ite_eq_right u,ite_eq_right v]
    simp only [prior,Nat.pow_succ]

theorem finish_by (Q : ℕ → A) (n i gas : ℕ) (h : Stable Q (i+gas) n) :
    ∃ t ≤ gas, Ends (reader Q) n (Q n) (prior n i) (n / 2^i) (halves t) := by
  induction gas generalizing i with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    change (reader Q).act (prior n i) (n / 2^i % 2) = .inl (Q n)
    change Stable Q i n at h
    rw [reader_step, ite_eq_left h]
  | succ gas ih =>
    by_cases v : Stable Q i n
    · refine ⟨0,Nat.zero_le _,?_⟩
      change (reader Q).act (prior n i) (n / 2^i % 2) = .inl (Q n)
      rw [reader_step, ite_eq_left v]
    · have h' : Stable Q (i+1+gas) n := by rw [show i+1+gas=i+(gas+1) by omega]; exact h
      obtain ⟨t,ht,tail⟩ := ih (i+1) h'
      refine ⟨t+1,Nat.succ_le_succ ht,?_⟩
      rw [halves_succ, Ends]
      refine ⟨prior n (i+1),?_,?_⟩
      · rw [reader_step, ite_eq_right v]
      · rw [step,Nat.div_div_eq_div_mul,← Nat.pow_succ]
        exact tail

theorem sufficient (h : Stable Q k n) :
    ∃ t ≤ k, Ends (reader Q) n (Q n) (reader Q).start n (halves t) := by
  have g : Stable Q (0+k) n := by simpa only [zero_add] using h
  have init : prior n 0 = (reader Q).start := by simp [reader,prior,Nat.mod_one]
  simpa only [init,pow_zero,Nat.div_one] using finish_by Q n 0 k g

/-- A single policy competes with all budgets at once. -/
def Within (p : Policy A M) (Q : ℕ → A) (budget : ℕ → ℕ) : Prop :=
  ∀ n, ∃ w, Ends p n (Q n) p.start n w ∧ Fits (budget n) (budget n) w

theorem within_solves {budget : ℕ → ℕ} (h : Within p Q budget) : Solves p Q := by
  intro n
  obtain ⟨w,hw,_⟩ := h n
  exact ⟨w,hw⟩

theorem optimal (Q : ℕ → A) (budget : ℕ → ℕ) :
    (∃ (M : Type) (p : Policy A M), Within p Q budget) ↔
      (∀ n, Stable Q (budget n) n) := by
  constructor
  · rintro ⟨M,p,h⟩ n
    obtain ⟨w,hw,fit⟩ := h n
    exact local_bound (within_solves h) hw fit
  · intro h
    refine ⟨_,reader Q,fun n => ?_⟩
    obtain ⟨t,ht,stop⟩ := sufficient (h n)
    exact ⟨halves t,stop,halves_fit _ ht⟩

theorem criterion (Q : ℕ → A) :
    (∃ (M : Type) (p : Policy A M), Solves p Q) ↔ ∀ n, ∃ k, Stable Q k n := by
  constructor
  · rintro ⟨M,p,h⟩
    exact necessary h
  · intro f
    refine ⟨_,reader Q,fun n => ?_⟩
    obtain ⟨k,h⟩ := f n
    obtain ⟨t,_,e⟩ := sufficient h
    exact ⟨halves t,e⟩

/-- No single origin can be recognized although every pair can be separated. The question concerns
the state before any intervention. -/
theorem singleton_impossible (z : ℕ) :
    ¬ ∃ (M : Type) (p : Policy Bool M), Solves p (fun n => decide (n = z)) := by
  rw [criterion]
  intro f
  obtain ⟨k,h⟩ := f z
  have e := h _ (neighbour k z)
  simp at e

/-- Position of the first zero counting from the units. The expansion is continued with zeros.
Every natural number has such a position. -/
def firstZero (n : ℕ) : ℕ :=
  if n%2 = 0 then 0 else firstZero (n/2) + 1
termination_by n
decreasing_by omega

def mark : ℕ → Bool
  | 0 => false
  | t+1 => !(mark t)

theorem mark_odd (t : ℕ) : mark t = true ↔ t%2 = 1 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [mark,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,ih]
    omega

def question (n : ℕ) := mark (firstZero n)

def toggle : Policy Bool Bool where
  start := false
  act s bit := if bit=0 then .inl s else .inr (half,!s)

theorem toggle_run (n x : ℕ) (s : Bool) :
    Ends toggle n (if s then !question x else question x) s x (halves (firstZero x)) := by
  induction x using Nat.strongRecOn generalizing s with
  | ind x ih =>
    by_cases v : x%2=0
    · have h : firstZero x = 0 := by rw [firstZero,ite_eq_left v]
      cases s <;> simp [h,question,mark,halves,Ends,toggle,v]
    · have h : firstZero x = firstZero (x/2)+1 := by rw [firstZero,ite_eq_right v]
      have g : question x = !question (x/2) := by unfold question; rw [h,mark]
      rw [h,halves_succ,Ends]
      refine ⟨!s,by simp [toggle,v],?_⟩
      have tail := ih (x/2) (by omega) (!s)
      cases s <;> simpa [step,g] using tail

theorem toggle_solves : Solves toggle question := by
  intro n
  exact ⟨_,toggle_run n n false⟩

theorem no_early_odd (h : n%2=1) : ¬ Stable question 0 n := by
  intro all
  have wrong := (all 1 (base.mpr h)).symm.trans (all 3 (base.mpr h))
  have ne : question 1 ≠ question 3 := by decide +kernel
  exact ne wrong

theorem required (n k : ℕ) (h : Stable question k n) : firstZero n ≤ k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases v : n%2=0
    · rw [firstZero,ite_eq_left v]
      exact Nat.zero_le _
    · have hn : n%2=1 := by omega
      cases k with
      | zero => exact (no_early_odd hn h).elim
      | succ k =>
        rw [firstZero,ite_eq_right v]
        apply Nat.succ_le_succ
        apply ih (n/2) (by omega)
        intro r hr
        have hn' : Same (k+1) n (2*r+1) :=
          split.mpr ⟨by omega,by rw [show (2*r+1)/2 = r by omega];exact hr⟩
        have eq := h _ hn'
        unfold question at eq ⊢
        have w : (2*r+1)%2 ≠ 0 := by omega
        have ee : firstZero (2*r+1) = firstZero r + 1 := by
          rw [firstZero,ite_eq_right w,show (2*r+1)/2 = r by omega]
        have en : firstZero n = firstZero (n/2)+1 := by rw [firstZero,ite_eq_right v]
        rw [ee,en,mark,mark] at eq
        simpa only [Bool.not_not] using congrArg Bool.not eq

theorem sharp (k n : ℕ) : Stable question k n ↔ firstZero n ≤ k :=
  ⟨required n k,fun h => local_bound toggle_solves (toggle_run n n false) (halves_fit _ h)⟩

def ones : ℕ → ℕ
  | 0 => 0
  | t+1 => 2 * ones t + 1

theorem ones_count (t : ℕ) : firstZero (ones t) = t := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have odd : (2 * ones t + 1)%2 ≠ 0 := by omega
    rw [ones,firstZero,ite_eq_right odd,show (2 * ones t + 1)/2=ones t by omega,ih]

theorem unbounded :
    ¬ ∃ (k : ℕ) (M : Type) (p : Policy Bool M), Within p question (fun _ => k) := by
  rintro ⟨k,M,p,h⟩
  have g : Stable question k (ones (k+1)) :=
    (optimal question (fun _ => k)).mp ⟨M,p,h⟩ (ones (k+1))
  have t := required _ _ g
  rw [ones_count] at t
  omega

theorem output (h : Ends p n a s x w) : ∃ t : M, ∃ d : ℕ, d < 2 ∧ p.act t d = .inl a := by
  induction w generalizing s x with
  | nil => exact ⟨s,x%2,Nat.mod_lt _ (by decide),h⟩
  | cons u w ih =>
    obtain ⟨t,_,g⟩ := h
    exact ih g

/-- With a single state one would have to stop on either bit if both answers are to be possible. -/
theorem memory_needed {p : Policy Bool M} (h : Solves p question) : Nontrivial M := by
  obtain ⟨w,hw⟩ := h 0
  obtain ⟨v,hv⟩ := h 1
  obtain ⟨s,c,hc,ec⟩ := output hw
  obtain ⟨t,d,hd,ed⟩ := output hv
  by_contra sub
  have eq (a b : M) : a = b := by
    by_contra ne
    exact sub ⟨a,b,ne⟩
  rw [eq s p.start] at ec
  rw [eq t p.start] at ed
  have ne : c ≠ d := by
    intro same
    have q : question 0 ≠ question 1 := by decide +kernel
    rw [same] at ec
    exact q (Sum.inl.inj (ec.symm.trans ed))
  obtain ⟨l,hl⟩ := h 3
  have tc : ∃ a : Bool, p.act p.start 1 = .inl a := by
    rcases (show c = 1 ∨ d = 1 by omega) with z|z
    · exact ⟨_,z ▸ ec⟩
    · exact ⟨_,z ▸ ed⟩
  obtain ⟨a,ha⟩ := tc
  have a1 : Ends p 1 a p.start 1 [] := ha
  have a3 : Ends p 3 a p.start 3 [] := ha
  have bad : question 1 ≠ question 3 := by decide +kernel
  exact bad ((deterministic hv a1).2.trans (deterministic a3 hl).2)

end Mitades
