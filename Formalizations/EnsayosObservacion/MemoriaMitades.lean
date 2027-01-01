/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.EnsayosObservacion.Mitades
public import Mathlib.Data.Fintype.Prod

/-!
# What a simulator of the halving box has to remember

Given a single initial load that may depend on the hidden number, the simulator must produce the
initial parity and the parity after each admissible command. A reader of the whole word and a
deterministic simulator updated step by step are studied. Each trial allows up to `k` halvings and
any finite number of successors. With reset, the same origin and the budget are restored. Memory
states are counted; computation time is not, and forbidden words need not be detected.

## Main results

* `file_iff`: the initial code must distinguish all required remainders.
* `forward_lower`: least number of states for a single run without reset.
* `pair_injective`: with reset, all pairs of phases must already be distinguished after successors.
* `exact_memory`: one phase suffices without reset; two independent phases suffice and are necessary
  with reset.
* `first_cases`: with no halving the minimum goes from 2 to 4 states; with two, from 8 to 64.
-/

@[expose] public section

namespace MemoriaMitades

open Mitades Mitades.Move

variable {k j n m x y : ℕ} {w : List Move} {M : Type}

abbrev Phase (k : ℕ) := Fin (2^(k+1))

def code (k n : ℕ) : Phase k := ⟨n % (2^(k+1)),Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem encoded (k n : ℕ) : Same k (code k n) n := Nat.mod_modEq _ _

theorem code_iff : code k n = code k m ↔ Same k n m :=
  ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩

theorem recover (a : Phase k) : code k a.val = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

theorem reduce (l : j ≤ k) (h : Same j x y) : Same j (code k x) y :=
  Nat.ModEq.trans (smaller (encoded k x) l) h

/-- The file reader receives the whole word. There is no internal resource bound once the origin
is represented by an element of `M`. -/
def FileWorks (k : ℕ) (c : ℕ → M) : Prop :=
  ∃ read : M → List Move → List ℕ,
    ∀ n w, Fits k k w → read (c n) w = signals n n w

theorem file_iff (k : ℕ) (c : ℕ → M) :
    FileWorks k c ↔ ∀ n m, c n = c m → Same k n m := by
  constructor
  · rintro ⟨read,h⟩ n m e
    apply (experiment _ _ _).mp
    intro w ok
    rw [← h n w ok,← h m w ok,e]
  · intro refines
    classical
    let choose (s : M) : ℕ := if h : ∃ x, c x = s then h.choose else 0
    have lifts (n : ℕ) : c (choose (c n)) = c n := by
      have ex : ∃ x, c x = c n := ⟨n,rfl⟩
      unfold choose
      rw [dite_eq_left ex]
      exact ex.choose_spec
    refine ⟨fun s => signals (choose s) (choose s),fun n w ok => ?_⟩
    exact (experiment _ _ _).mpr (refines _ _ (lifts n)) w ok

theorem file_upper (k : ℕ) : FileWorks k (code k) :=
  (file_iff _ _).mpr fun _ _ h => code_iff.mp h

theorem file_lower [Fintype M] {c : ℕ → M} (h : FileWorks k c) :
    2^(k+1) ≤ Fintype.card M := by
  have inj : Function.Injective (fun a : Phase k => c a.val) := by
    intro a b e
    have f := code_iff.mpr ((file_iff _ _).mp h _ _ e)
    simpa only [recover] using f
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

/-- The machine receives a single initial load. Afterwards it knows the requested command, without
reading the true bits or the initial load again. -/
structure Box (M : Type) where
  load : ℕ → M
  update : M → Move → M
  see : M → ℕ

variable {b : Box M}

def future (b : Box M) : M → List Move → List ℕ
  | s, [] => [b.see s]
  | s, a :: w => b.see s :: future b (b.update s a) w

def Forward (k : ℕ) (b : Box M) : Prop :=
  ∀ n w, Fits k k w → reset ∉ w → future b (b.load n) w = signals n n w

def Repeating (k : ℕ) (b : Box M) : Prop :=
  ∀ n w, Fits k k w → future b (b.load n) w = signals n n w

theorem repeat_forward (h : Repeating k b) : Forward k b := fun n w ok _ => h n w ok

theorem no_restart (t : ℕ) : reset ∉ halves t := by simp [halves]

theorem forecast_file (h : Forward k b) : FileWorks k b.load := by
  refine (file_iff _ _).mpr fun n m e => (read_halves n m n m k).mp ?_
  rw [← h n _ (halves_fit k le_rfl) (no_restart k),
      ← h m _ (halves_fit k le_rfl) (no_restart k),e]

theorem forward_lower [Fintype M] (h : Forward k b) : 2^(k+1) ≤ Fintype.card M :=
  file_lower (forecast_file h)

/-- Try the next step on a small representative and reduce again. The simulator receives no counter
of halvings. -/
def walk (k : ℕ) : Box (Phase k) where
  load := code k
  update p a := code k (step 0 p.val a)
  see p := p.val % 2

def again (k : ℕ) : Box (Phase k × Phase k) where
  load n := (code k n,code k n)
  update s a := (s.1,code k (step s.1.val s.2.val a))
  see s := s.2.val % 2

theorem simulate {s t : Phase k} (ok : Fits k j w) (l : j ≤ k)
    (start : Same k s.val n) (here : Same j t.val x) :
    future (again k) (s,t) w = signals n x w := by
  induction w generalizing j t x with
  | nil => simp only [future,signals,again,now here]
  | cons a w ih =>
    rw [future,signals,List.cons.injEq]
    refine ⟨now here,?_⟩
    cases a with
    | more =>
      exact ih ok l (reduce l (succ_same here))
    | reset => exact ih ok le_rfl (reduce le_rfl start)
    | half =>
      obtain ⟨r,rfl,tail⟩ := ok
      have lr : r ≤ k := Nat.le_trans (Nat.le_succ _) l
      exact ih tail lr (reduce lr (Mitades.split.mp here).2)

theorem repeat_upper (k : ℕ) : Repeating k (again k) :=
  fun n _ ok => simulate ok le_rfl (encoded k n) (encoded k n)

theorem first_silent (k : ℕ) (s t : Phase k) (no : reset ∉ w) :
    future (walk k) t w = future (again k) (s,t) w := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    have tail : reset ∉ w := fun u => no (List.mem_cons_of_mem _ u)
    rw [future,future,List.cons.injEq]
    refine ⟨rfl,?_⟩
    cases a with
    | more => exact ih _ tail
    | half => exact ih _ tail
    | reset => exact (no List.mem_cons_self).elim

theorem forward_upper (k : ℕ) : Forward k (walk k) := by
  intro n w ok no
  exact (first_silent k (code k n) (code k n) no).trans (repeat_upper k n w ok)

/-- Every pair of phases is forced using successors only. For the second component one goes round
to the right and subtracts the origin. -/
def delay (p q : Phase k) := q.val + 2^(k+1) - p.val

theorem reach (p q : Phase k) : Same k (p.val + delay p q) q.val := by
  have e : p.val + delay p q = q.val + 2^(k+1) := by
    have := p.isLt
    unfold delay
    omega
  rw [e]
  exact Nat.ModEq.symm (neighbour _ _)

def advance (b : Box M) : M → ℕ → M
  | s,0 => s
  | s,t+1 => advance b (b.update s more) t

theorem strip {s : M} (t : ℕ)
    (e : future b s (List.replicate t more ++ w) =
        signals n x (List.replicate t more ++ w)) :
    future b (advance b s t) w = signals n (x+t) w := by
  induction t generalizing x s with
  | zero => simpa [advance] using e
  | succ t ih =>
    rw [List.replicate_succ,List.cons_append,future,signals,List.cons.injEq] at e
    rw [advance]
    have h := ih e.2
    simpa only [step,Nat.add_right_comm x 1,Nat.add_assoc] using h

theorem more_fit (t : ℕ) (u : Fits k j w) : Fits k j (List.replicate t more ++ w) := by
  induction t with
  | zero => simpa using u
  | succ t ih => rw [List.replicate_succ,List.cons_append];exact ih

def pairState (b : Box M) (z : Phase k × Phase k) : M :=
  advance b (b.load z.1.val) (delay z.1 z.2)

theorem read_after (h : Repeating k b) (p q : Phase k) (ok : Fits k k w) :
    future b (pairState b (p,q)) w = signals p.val q.val w := by
  have start : Same k p.val p.val := Nat.ModEq.refl _
  have g := h p.val _ (more_fit (delay p q) ok)
  exact (strip (delay p q) g).trans (shadow ok start (reach p q))

theorem pair_injective (h : Repeating k b) :
    Function.Injective (pairState (k:=k) b) := by
  rintro ⟨p,q⟩ ⟨r,s⟩ he
  have same (w : List Move) (ok : Fits k k w) :
      signals p.val q.val w = signals r.val s.val w := by
    rw [← read_after h p q ok,← read_after h r s ok,he]
  have ok : Fits k k (halves k) := halves_fit k le_rfl
  have first := same (reset :: halves k) ok
  rw [signals,signals,List.cons.injEq] at first
  have ini : Same k p.val r.val := (read_halves _ _ _ _ _).mp first.2
  have cur : Same k q.val s.val := (read_halves _ _ _ _ _).mp (same _ ok)
  have old := code_iff.mpr ini
  have current := code_iff.mpr cur
  rw [recover,recover] at old current
  exact Prod.ext old current

theorem repeat_lower [Fintype M] (h : Repeating k b) :
    2^(k+1) * 2^(k+1) ≤ Fintype.card M := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective _ (pair_injective h)

theorem exact_memory (k : ℕ) :
    (Forward k (walk k) ∧
      ∀ (T : Type) [Fintype T] (f : Box T), Forward k f →
         Fintype.card (Phase k) ≤ Fintype.card T) ∧
    (Repeating k (again k) ∧
      ∀ (T : Type) [Fintype T] (f : Box T), Repeating k f →
         Fintype.card (Phase k × Phase k) ≤ Fintype.card T) := by
  refine ⟨⟨forward_upper k,?_⟩,⟨repeat_upper k,?_⟩⟩
  · intro T _ f h
    simpa only [Fintype.card_fin] using forward_lower h
  · intro T _ f h
    simpa only [Fintype.card_prod,Fintype.card_fin] using repeat_lower h

theorem first_cases :
    Fintype.card (Phase 0) = 2 ∧ Fintype.card (Phase 0 × Phase 0) = 4 ∧
    Fintype.card (Phase 2) = 8 ∧ Fintype.card (Phase 2 × Phase 2) = 64 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  decide +kernel

end MemoriaMitades
