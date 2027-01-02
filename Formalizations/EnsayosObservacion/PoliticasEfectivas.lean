/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.EnsayosObservacion.Mitades
public import Mathlib.Computability.Partrec

/-!
# When a policy that knows when to stop can be programmed

The box of halvings with successor, reset to the same origin, and observation of the parity before
each decision. The memory has a primitive recursive encoding and the transition is a total
computable function. The policy does not receive the initial number. When the two conditions hold,
a reader that only asks for halvings suffices. The length of the branch is counted to obtain a
modulus. Internal computation time is not bounded, and the rule is not assumed optimal.

## Main results

* `first_stop`: the simulation finds the first answer at the correct instant.
* `computable_time`: with the origin written down, the length of the finite branch is computed.
* `necessity`: a solver provides both computable values and a computable modulus.
* `by_index`: the reader stops once the remainder gives the origin and its modulus is covered.
* `characterization`: the two conditions are also sufficient.
* `no_extra`: the button that halves and the initial signal suffice.
-/

@[expose] public section

namespace PoliticasEfectivas

open Mitades
open Computable

variable {M : Type}

/-- Zero asks for a halving, one adds one, and all other codes reset the origin. A present output
takes priority over the command. The controller receives only memory and bit, not the origin. -/
structure Program (M : Type) where
  start : M
  read : M → ℕ → Option Bool × ℕ × M

def opcode (d : ℕ) : Move :=
  if d = 0 then .half else if d = 1 then .more else .reset

def policy (p : Program M) : Policy Bool M where
  start := p.start
  act s b :=
    let z := p.read s b
    match z.1 with
    | some a => .inl a
    | none => .inr (opcode z.2.1,z.2.2)

variable {p : Program M} {n i k x : ℕ} {a : Bool} {s : M} {w : List Move}

/-- With the origin written down, the state of the box and the memory are simulated. The
transitions after the first answer are ignored when the result is read. -/
def tick (p : Program M) (n : ℕ) (cfg : M × ℕ) : M × ℕ :=
  let z := p.read cfg.1 (cfg.2 % 2)
  (z.2.2,step n cfg.2 (opcode z.2.1))

def simulate (p : Program M) (n : ℕ) : ℕ → M × ℕ :=
  Nat.rec (p.start,n) (fun _ z => tick p n z)

def report (p : Program M) (n i : ℕ) : Option Bool :=
  let z := simulate p n i
  (p.read z.1 (z.2 % 2)).1

theorem stops (h : (policy p).act s (x%2) = .inl a) :
    (p.read s (x%2)).1 = some a := by
  cases e : (p.read s (x%2)).1 with
  | none => simp [policy,e] at h
  | some b =>
    simp [policy,e] at h
    exact congrArg some h

theorem moves {u : Move} {t : M}
    (h : (policy p).act s (x%2) = .inr (u,t)) :
    (p.read s (x%2)).1 = none ∧ tick p n (s,x) = (t,step n x u) := by
  cases e : (p.read s (x%2)).1 with
  | some b => simp [policy,e] at h
  | none =>
    simp [policy,e] at h
    exact ⟨rfl,Prod.ext h.2 (congrArg (step n x) h.1)⟩

theorem first_stop (run : Ends (policy p) n a s x w)
    (ini : simulate p n i = (s,x)) :
    report p n (i+w.length) = some a ∧
    ∀ j < w.length, report p n (i+j) = none := by
  induction w generalizing s x i with
  | nil =>
    refine ⟨?_,fun j h => (Nat.not_lt_zero j h).elim⟩
    change (policy p).act _ _ = _ at run
    simpa only [List.length_nil,Nat.add_zero,report,ini] using stops run
  | cons u w ih =>
    obtain ⟨t,cmd,tail⟩ := run
    have d := moves (n:=n) cmd
    have ini' : simulate p n (i+1) = (t,step n x u) := by
      change tick p n (simulate p n i) = _
      rw [ini,d.2]
    obtain ⟨last,earlier⟩ := ih tail ini'
    rw [List.length_cons]
    refine ⟨by rw [show i+(w.length+1) = i+1+w.length by omega]; exact last,?_⟩
    intro j lt
    cases j with
    | zero => simpa only [Nat.add_zero,report,ini] using d.1
    | succ j =>
      rw [show i+(j+1) = i+1+j by omega]
      exact earlier j (Nat.lt_of_succ_lt_succ lt)

theorem exact_time (run : Ends (policy p) n a p.start n w) :
    report p n w.length = some a ∧
    w.length ∈ Nat.rfind (fun j => Part.some (report p n j).isSome) := by
  obtain ⟨last,early⟩ := first_stop run (i:=0) rfl
  simp only [zero_add] at last early
  refine ⟨last,Nat.mem_rfind.mpr ⟨?_,?_⟩⟩
  · simp [last]
  · intro j lt
    simp [early j lt]

section Computation
variable {X Y : Type} [Primcodable X] [Primcodable Y]

theorem pow_two : Computable fun n : ℕ => 2^n :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp.comp (const 2) Computable.id

theorem choose_le {f g : X → ℕ} {y z : X → Y}
    (hf : Computable f) (hg : Computable g) (hy : Computable y) (hz : Computable z) :
    Computable fun x => if f x ≤ g x then y x else z x := by
  simpa only [Bool.cond_decide] using
    (Primrec.nat_le.decide.to_comp.comp hf hg).cond hy hz

theorem choose_eq {f g : X → ℕ} {y z : X → Y}
    (hf : Computable f) (hg : Computable g) (hy : Computable y) (hz : Computable z) :
    Computable fun x => if f x = g x then y x else z x := by
  have eq : PrimrecRel (@Eq ℕ) := Primrec.eq
  simpa only [Bool.cond_decide] using
    (eq.decide.to_comp.comp hf hg).cond hy hz

variable [Primcodable M]

def Effective (p : Program M) : Prop := Computable₂ p.read

theorem tick_computable (eff : Effective p) : Computable₂ (tick p) := by
  have hn : Computable (fun z : ℕ × M × ℕ => z.1) := fst
  have hs : Computable (fun z : ℕ × M × ℕ => z.2.1) := fst.comp snd
  have hx : Computable (fun z : ℕ × M × ℕ => z.2.2) := snd.comp snd
  have hr := Computable₂.comp eff hs (Primrec.nat_mod.to_comp.comp hx (const 2))
  have hd := fst.comp (snd.comp hr)
  have ht := snd.comp (snd.comp hr)
  have a := Primrec.nat_div.to_comp.comp hx (const 2)
  have b := Primrec.nat_add.to_comp.comp hx (const 1)
  have H := ht.pair (choose_eq hd (const 0) a (choose_eq hd (const 1) b hn))
  change Computable (fun z : ℕ × M × ℕ => tick p z.1 z.2)
  refine H.of_eq ?_
  rintro ⟨n,t,x⟩
  by_cases e : (p.read t (x % 2)).2.1 = 0
  · simp [tick,opcode,step,e]
  by_cases f : (p.read t (x % 2)).2.1 = 1 <;> simp [tick,opcode,step,e,f]

theorem sim_computable (eff : Effective p) : Computable₂ (simulate p) := by
  have f : Computable (fun x : ℕ × ℕ => x.2) := snd
  have g : Computable (fun x : ℕ × ℕ => (p.start,x.1)) := (const _).pair fst
  have h : Computable₂ (fun x : ℕ × ℕ => fun z : ℕ × (M × ℕ) => tick p x.1 z.2) :=
    ((tick_computable eff).comp (fst.comp fst) (snd.comp snd)).to₂
  exact (Computable.nat_rec f g h).to₂

theorem report_computable (eff : Effective p) : Computable₂ (report p) := by
  have u : Computable (fun z : ℕ × ℕ => simulate p z.1 z.2) := sim_computable eff
  have b := Primrec.nat_mod.to_comp.comp (snd.comp u) (const 2)
  exact (fst.comp (Computable₂.comp eff (fst.comp u) b)).to₂

theorem computable_time (eff : Effective p) {Q : ℕ → Bool} {v : ℕ → List Move}
    (run : ∀ n, Ends (policy p) n (Q n) p.start n (v n)) :
    Computable (fun n => (v n).length) := by
  have b : Computable₂ (fun n i => (report p n i).isSome) :=
    (Primrec.option_isSome.to_comp.comp (report_computable eff)).to₂
  exact (Partrec.rfind b.partrec₂).of_eq_tot fun n => (exact_time (run n)).2

end Computation

def HasModulus (Q : ℕ → Bool) : Prop :=
  ∃ m : ℕ → ℕ, Computable m ∧ ∀ n, Stable Q (m n) n

def Solvable (Q : ℕ → Bool) : Prop :=
  ∃ (M : Type) (enc : Primcodable M) (p : Program M), @Effective M enc p ∧ Solves (policy p) Q

theorem necessity {Q : ℕ → Bool} (can : Solvable Q) :
    Computable Q ∧ HasModulus Q := by
  obtain ⟨M,enc,p,eff,ok⟩ := can
  let _ : Primcodable M := enc
  obtain ⟨v,run⟩ := Classical.axiomOfChoice ok
  have clk := computable_time eff (v:=v) run
  refine ⟨Computable.option_some_iff.mp ?_,⟨_,clk,fun n => ?_⟩⟩
  · exact ((report_computable eff).comp Computable.id clk).of_eq
      fun n => (exact_time (run n)).1
  · exact local_bound ok (run n) (feasible _ le_rfl le_rfl)

/-- The memory before observation `i` is `(i, n mod 2 ^ i)`. The constancy of an infinite class is
never queried. -/
def scan (Q : ℕ → Bool) (m : ℕ → ℕ) : Program (ℕ × ℕ) where
  start := (0,0)
  read s b :=
    let r := s.2 + 2^s.1 * b
    (if m r ≤ s.1 then some (Q r) else none,0,s.1+1,r)

theorem scan_computable {Q : ℕ → Bool} {m : ℕ → ℕ} (cq : Computable Q)
    (cm : Computable m) : Effective (scan Q m) := by
  have i : Computable (fun z : (ℕ × ℕ) × ℕ => z.1.1) := fst.comp fst
  have r := Primrec.nat_add.to_comp.comp (snd.comp fst)
    (Primrec.nat_mul.to_comp.comp (pow_two.comp i) snd)
  have response := choose_le (cm.comp r) i (option_some.comp (cq.comp r)) (const none)
  have next := Primrec.nat_add.to_comp.comp i (const 1)
  exact (response.pair ((const (0:ℕ)).pair (next.pair r))).to₂

def ready (m : ℕ → ℕ) (n i : ℕ) := m (n % 2^(i+1)) ≤ i

instance (m : ℕ → ℕ) (n i : ℕ) : Decidable (ready m n i) :=
  inferInstanceAs (Decidable (m (n % 2^(i+1)) ≤ i))

theorem enough (m : ℕ → ℕ) (n i : ℕ) (h : m n ≤ i) (size : n < 2^(i+1)) :
    ready m n i := by
  unfold ready
  rwa [Nat.mod_eq_of_lt size]

theorem scan_step {Q : ℕ → Bool} {m : ℕ → ℕ} (modulus : ∀ y, Stable Q (m y) y)
    (n i : ℕ) :
    (policy (scan Q m)).act (prior n i) (n / 2^i % 2) =
    if ready m n i then .inl (Q n) else .inr (.half, prior n (i+1)) := by
  let r := n % (2^i*2)
  have e : Same i r n := by
    unfold Same
    rw [Nat.pow_succ]
    exact Nat.mod_modEq _ _
  have cond : ready m n i ↔ m r ≤ i := by
    simp only [ready,r,Nat.pow_succ]
  by_cases v : ready m n i
  · have yes := cond.mp v
    have eq := stable_more (modulus r) yes n e
    unfold r at yes eq
    rw [ite_eq_left v]
    simp only [policy,scan,prior,← Nat.mod_mul,ite_eq_left yes,eq]
  · have no := mt cond.mpr v
    unfold r at no
    rw [ite_eq_right v]
    simp only [policy,scan,prior,← Nat.mod_mul,ite_eq_right no,Nat.pow_succ,opcode]
    rfl

theorem scan_limit {Q : ℕ → Bool} {m : ℕ → ℕ} (modulus : ∀ y, Stable Q (m y) y)
    (n i fuel : ℕ) (can : ready m n (i+fuel)) :
    ∃ t ≤ fuel, Ends (policy (scan Q m)) n (Q n) (prior n i) (n/2^i) (halves t) := by
  induction fuel generalizing i with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    change (policy (scan Q m)).act (prior n i) (n / 2^i % 2) = .inl (Q n)
    change ready m n i at can
    rw [scan_step modulus,ite_eq_left can]
  | succ fuel ih =>
    by_cases v : ready m n i
    · refine ⟨0,Nat.zero_le _,?_⟩
      change (policy (scan Q m)).act (prior n i) (n / 2^i % 2) = .inl (Q n)
      rw [scan_step modulus,ite_eq_left v]
    · have h : ready m n (i+1+fuel) := by
        rw [show i+1+fuel=i+(fuel+1) by omega]
        exact can
      obtain ⟨t,ht,tail⟩ := ih (i+1) h
      refine ⟨t+1,Nat.succ_le_succ ht,?_⟩
      rw [halves_succ, Ends]
      refine ⟨prior n (i+1),?_,?_⟩
      · rw [scan_step modulus,ite_eq_right v]
      · rw [step,Nat.div_div_eq_div_mul,← Nat.pow_succ]
        exact tail

theorem by_index {Q : ℕ → Bool} {m : ℕ → ℕ} (modulus : ∀ y, Stable Q (m y) y)
    (n k : ℕ) (large : m n ≤ k) (size : n < 2^(k+1)) :
    ∃ t ≤ k, Ends (policy (scan Q m)) n (Q n) (0,0) n (halves t) := by
  have h : ready m n (0+k) := by simpa only [zero_add] using enough m n k large size
  have init : prior n 0 = (0,0) := by simp [prior,Nat.mod_one]
  simpa only [init,pow_zero,Nat.div_one] using scan_limit modulus n 0 k h

theorem scan_solves {Q : ℕ → Bool} {m : ℕ → ℕ} (modulus : ∀ y, Stable Q (m y) y) :
    Solves (policy (scan Q m)) Q := by
  intro n
  let b := max n (m n)
  have size : n < 2^(b+1) :=
    lt_trans (Nat.lt_succ_of_le (le_max_left n (m n))) Nat.lt_two_pow_self
  obtain ⟨t,_,h⟩ := by_index modulus n b (le_max_right _ _) size
  exact ⟨halves t,h⟩

theorem characterization (Q : ℕ → Bool) :
    Solvable Q ↔ Computable Q ∧ HasModulus Q := by
  refine ⟨necessity,?_⟩
  rintro ⟨cq,m,cm,modulus⟩
  exact ⟨ℕ × ℕ,inferInstance,scan Q m,scan_computable cq cm,scan_solves modulus⟩

/-- The command code is never successor or reset. -/
theorem only_halves (Q : ℕ → Bool) (m : ℕ → ℕ) (s : ℕ × ℕ) (b : ℕ) :
    ((scan Q m).read s b).2.1 = 0 := rfl

theorem no_extra (Q : ℕ → Bool) (h : Solvable Q) :
    ∃ (m : ℕ → ℕ), Computable m ∧ Effective (scan Q m) ∧ Solves (policy (scan Q m)) Q := by
  obtain ⟨cq,m,cm,modulus⟩ := necessity h
  exact ⟨m,cm,scan_computable cq cm,scan_solves modulus⟩

/-- A positive control in which the algorithm stops at the first bit. -/
def parity (n : ℕ) : Bool := decide (n % 2 = 1)

theorem parity_computable : Computable parity := by
  have eq : PrimrecRel (@Eq ℕ) := Primrec.eq
  exact eq.decide.to_comp.comp
    (Primrec.nat_mod.to_comp.comp Computable.id (const 2)) (const 1)

theorem parity_solvable : Solvable parity := by
  refine (characterization _).mpr ⟨parity_computable,fun _ => 0,const 0,?_⟩
  intro n y eq
  unfold parity
  rw [now eq]

theorem singleton_failure (z : ℕ) : ¬ Solvable (fun n => decide (n = z)) := by
  rintro ⟨_,_,p,_,h⟩
  exact singleton_impossible z ⟨_,policy p,h⟩

end PoliticasEfectivas
