/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Identifying the initial state, with and without reset

A deterministic Moore machine in which every state is a possible origin. The present output is read
first. With an exact reset to the origin, separating every pair of states is equivalent to having a
common battery of trials when there are finitely many states. Without reset this implication fails
from four states on, even with adaptive control. The star machine shows that the number of trials is
optimal. The problem goes back to Moore (1956), Theorem 1. No physical reset mechanism is assumed.

## Main results

* `reinicios`: with `n` states and `c` initial outputs, `n - c` additional trials suffice when all
  pairs can be separated.
* `ajustada`: in a family with two outputs, `n - 2` trials are needed and suffice.
* `ajustada_adaptativa`: the lower bound holds when each trial is chosen from what has been seen,
  and all outputs of each trial are recorded.
* `hasta_tres`: with at most three states the origin can be identified without reset.
* `minimo`: a four-state witness against every deterministic memory.
-/

@[expose] public section

namespace OrigenMoore

open Function
open scoped Classical

variable {A X O M : Type} (S : DFA A X) (q : X → O)

/-- The present output is observed and, after each press, the new one.
Transitions depend only on the input and the actual state. -/
def separa : Prop :=
  ∀ x y, x ≠ y → ∃ w : List A, q (S.evalFrom x w) ≠ q (S.evalFrom y w)

/-- Each word of the list is tried from the same unknown origin. Only the last output of each
trial is kept. The initial output is recorded once. -/
def datos (W : List (List A)) (x : X) : O × List O :=
  (q x, W.map fun w => q (S.evalFrom x w))

theorem datos_iff (W : List (List A)) (x y : X) :
    datos S q W x = datos S q W y ↔
      q x = q y ∧ ∀ w ∈ W, q (S.evalFrom x w) = q (S.evalFrom y w) := by
  simp only [datos, Prod.mk.injEq, List.map_inj_left]

theorem necesidad {W : List (List A)} (h : Injective (datos S q W)) : separa S q := by
  intro x y ne
  by_contra hp
  have eq (w : List A) : q (S.evalFrom x w) = q (S.evalFrom y w) :=
    Classical.byContradiction fun p => hp ⟨w,p⟩
  exact ne (h ((datos_iff S q W x y).mpr ⟨eq [],fun w _ => eq w⟩))

variable (W : List (List A)) (w : List A)

abbrev Filas := Set.range (datos S q W)

def fila (x : X) : Filas S q W := ⟨datos S q W x,x,rfl⟩

/-- Forgetting the first trial maps onto the previous table. -/
def olvida : Filas S q (w :: W) → Filas S q W :=
  fun p => ⟨(p.val.1,p.val.2.tail), by
    obtain ⟨x,h⟩ := p.property
    exact ⟨x,by rw [← h]; rfl⟩⟩

theorem olvida_sobre : Surjective (olvida S q W w) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨fila S q (w :: W) x,rfl⟩

section Conteo
variable [Fintype X]

noncomputable def cuenta := Fintype.card (Filas S q W)

theorem sube {x y : X} (e : datos S q W x = datos S q W y)
    (d : q (S.evalFrom x w) ≠ q (S.evalFrom y w)) :
    cuenta S q W < cuenta S q (w :: W) := by
  apply Fintype.card_lt_of_surjective_not_injective (olvida S q W w) (olvida_sobre S q W w)
  intro hinj
  have ee : olvida S q W w (fila S q (w::W) x) =
            olvida S q W w (fila S q (w::W) y) := Subtype.ext e
  have h : datos S q (w::W) x = datos S q (w::W) y := congrArg Subtype.val (hinj ee)
  exact d (((datos_iff S q (w::W) x y).mp h).2 w List.mem_cons_self)

theorem cuenta_le : cuenta S q W ≤ Fintype.card X :=
  Fintype.card_range_le (datos S q W)

/-- One word for each strict refinement. Neither a bound on the size of the alphabet nor a search
procedure for words is used. -/
theorem completar (s : separa S q) (k : ℕ) (c : Fintype.card X ≤ cuenta S q W + k) :
    ∃ V, Injective (datos S q V) ∧ V.length ≤ W.length + k := by
  induction k generalizing W with
  | zero =>
    refine ⟨W,?_,le_rfl⟩
    intro x y h
    by_contra ne
    obtain ⟨u,d⟩ := s x y ne
    have := sube S q W u h d
    have := cuenta_le S q (u::W)
    omega
  | succ k ih =>
    by_cases listo : Injective (datos S q W)
    · exact ⟨W,listo,Nat.le_add_right _ _⟩
    obtain ⟨x,y,h,ne⟩ := Function.not_injective_iff.mp listo
    obtain ⟨u,d⟩ := s x y ne
    have mas := sube S q W u h d
    obtain ⟨V,hV,l⟩ := ih (u::W) (by omega)
    rw [List.length_cons] at l
    exact ⟨V,hV,by omega⟩

theorem reinicios (s : separa S q) :
    ∃ V, Injective (datos S q V) ∧ V.length ≤ Fintype.card X - cuenta S q [] := by
  simpa only [List.length_nil, Nat.zero_add] using
    completar S q [] s (Fintype.card X - cuenta S q []) (by omega)

theorem reconoce_iff : (∃ V, Injective (datos S q V)) ↔ separa S q :=
  ⟨fun ⟨_,h⟩ => necesidad S q h, fun h => (reinicios S q h).imp fun _ p => p.1⟩

theorem dos_senales (s : separa S q) (n : 1 < Fintype.card X) :
    1 < cuenta S q [] := by
  obtain ⟨x,y,h⟩ := Fintype.one_lt_card_iff.mp n
  obtain ⟨u,hu⟩ := s x y h
  refine Fintype.one_lt_card_iff.mpr ⟨fila S q [] (S.evalFrom x u),
    fila S q [] (S.evalFrom y u),?_⟩
  intro eq
  exact hu (congrArg (fun p : Filas S q [] => p.val.1) eq)

theorem tres_o_menos (s : separa S q) (n : Fintype.card X ≤ 3) :
    ∃ u : List A, Injective (fun x => (q x,q (S.evalFrom x u))) := by
  have corto : Fintype.card X - cuenta S q [] ≤ 1 := by
    by_cases h : 1 < Fintype.card X
    · have := dos_senales S q s h
      omega
    · omega
  obtain ⟨V,h,l⟩ := reinicios S q s
  have hl := le_trans l corto
  cases V with
  | nil =>
    refine ⟨[],fun x y eq => h ?_⟩
    exact Prod.ext (congrArg (fun p : O × O => p.1) eq) rfl
  | cons u v =>
    cases v with
    | nil =>
      refine ⟨u,fun x y eq => h ?_⟩
      exact Prod.ext (congrArg (fun p : O × O => p.1) eq) (congrArg (fun o => [o]) (congrArg (fun p : O × O => p.2) eq))
    | cons => simp at hl

end Conteo

/-- The memory may contain the whole history. The left value is a guess of the origin, the right
one asks for a press. -/
abbrev Politica (A X O M : Type) := M → O → X ⊕ (A × M)

def correr (p : Politica A X O M) : ℕ → M → X → Option X
  | 0, _, _ => none
  | n+1, m, x =>
    match p m (q x) with
    | .inl y => some y
    | .inr (a,m') => correr p n m' (S.step x a)

def reconoce (p : Politica A X O M) (m : M) : Prop :=
  ∀ x, ∃ n, correr S q p n m x = some x

theorem estable (p : Politica A X O M) (m : M) (x y : X) (n k : ℕ)
    (h : correr S q p n m x = some y) :
    correr S q p (n+k) m x = some y := by
  induction n generalizing m x with
  | zero => simp [correr] at h
  | succ n ih =>
    rw [Nat.succ_add, correr]
    rw [correr] at h
    cases e : p m (q x) with
    | inl z => rw [e] at h; exact h
    | inr z =>
      rcases z with ⟨a,m'⟩
      rw [e] at h
      exact ih m' (S.step x a) h

theorem colision (p : Politica A X O M) (m : M) {x y : X} (d : x ≠ y)
    (e : ∀ n, correr S q p n m x = correr S q p n m y) :
    ¬ reconoce S q p m := by
  intro r
  obtain ⟨k, hk⟩ := r x
  obtain ⟨l, hl⟩ := r y
  have hx := estable S q p m x x k l hk
  have hy := estable S q p m y y l k hl
  rw [e, Nat.add_comm, hy] at hx
  exact d (Option.some.inj hx.symm)

abbrev EstadoPlan (A O : Type) := Unit ⊕ (O × List A)

def pasoPlan (d : O × O → X) (i : O) (w : List A) (v : O) :
    X ⊕ (A × EstadoPlan A O) :=
  match w with
  | [] => .inl (d (i,v))
  | a::r => .inr (a,.inr (i,r))

def plan (d : O × O → X) (u : List A) : Politica A X O (EstadoPlan A O)
  | .inl _, v => pasoPlan d v u v
  | .inr (i,w), v => pasoPlan d i w v

theorem fidelidad (d : O × O → X) (u w : List A) (i : O) (x : X) :
    correr S q (plan d u) (w.length+1) (.inr (i,w)) x =
      some (d (i,q (S.evalFrom x w))) := by
  induction w generalizing x with
  | nil => rfl
  | cons a r ih => exact ih (S.step x a)

theorem inicio (d : O × O → X) (u : List A) (x : X) :
    correr S q (plan d u) (u.length+1) (.inl ()) x =
      some (d (q x,q (S.evalFrom x u))) := by
  rw [correr]
  have h := fidelidad S q d u u (q x) x
  rw [correr] at h
  exact h

theorem una_palabra (u : List A)
    (h : Injective (fun x => (q x,q (S.evalFrom x u)))) :
    ∃ p : Politica A X O (EstadoPlan A O), reconoce S q p (.inl ()) := by
  let _ : Nonempty X := ⟨S.start⟩
  let f : X → O × O := fun x => (q x,q (S.evalFrom x u))
  refine ⟨plan (invFun f) u, fun x => ⟨u.length+1,?_⟩⟩
  rw [inicio]
  exact congrArg some (leftInverse_invFun h x)

theorem hasta_tres [Fintype X] (s : separa S q) (n : Fintype.card X ≤ 3) :
    ∃ p : Politica A X O (EstadoPlan A O), reconoce S q p (.inl ()) := by
  obtain ⟨w,hw⟩ := tres_o_menos S q s n
  exact una_palabra S q w hw

theorem mismo_futuro (p : Politica A X O M) (m : M) (x y : X)
    (e : ∀ w, q (S.evalFrom x w) = q (S.evalFrom y w)) (n : ℕ) :
    correr S q p n m x = correr S q p n m y := by
  induction n generalizing m x y with
  | zero => rfl
  | succ n ih =>
    rw [correr, correr, show q x = q y from e []]
    cases p m (q y) with
    | inl => rfl
    | inr z =>
      rcases z with ⟨a,m'⟩
      exact ih m' (S.step x a) (S.step y a) (fun w => e (a::w))

theorem necesaria_adaptativa (p : Politica A X O M) (m : M) (r : reconoce S q p m) :
    separa S q := by
  intro x y ne
  by_contra hp
  have eq (w : List A) : q (S.evalFrom x w) = q (S.evalFrom y w) :=
    Classical.byContradiction fun t => hp ⟨w,t⟩
  exact colision S q p m ne (mismo_futuro S q p m x y eq) r

/- One lit state, one neutral dark state and one name for each button. The right first press
turns the light on. A wrong one erases the name. -/
variable (I : Type)

abbrev E := Option (Option I)

def luz : E I → Bool
  | none => true
  | some _ => false

variable [DecidableEq I]

def estrella : DFA I (E I) where
  start := some none
  accept := ∅
  step x a :=
    match x with
    | none => none
    | some none => some none
    | some (some b) => if a = b then none else some none

theorem nombres : separa (estrella I) (luz I) := by
  intro x y ne
  rcases x with _ | (_ | i) <;> rcases y with _ | (_ | j)
  · exact False.elim (ne rfl)
  · exact ⟨[],Ne.symm Bool.false_ne_true⟩
  · exact ⟨[],Ne.symm Bool.false_ne_true⟩
  · exact ⟨[],Bool.false_ne_true⟩
  · exact False.elim (ne rfl)
  · exact ⟨[j],by simp [estrella, luz]⟩
  · exact ⟨[],Bool.false_ne_true⟩
  · exact ⟨[i],by simp [estrella, luz]⟩
  · have d : i ≠ j := fun h => ne (by rw [h])
    exact ⟨[i],by simp [estrella, luz, d]⟩

theorem pierde [Nontrivial I] (p : Politica I (E I) Bool M) (m : M) :
    ∃ b : I, ∀ n, correr (estrella I) (luz I) p n m (some none) =
      correr (estrella I) (luz I) p n m (some (some b)) := by
  cases e : p m false with
  | inl z =>
    obtain ⟨b⟩ := (inferInstance : Nonempty I)
    refine ⟨b,?_⟩
    rintro (_|n)
    · rfl
    · simp [correr, luz, e]
  | inr z =>
    rcases z with ⟨a,m'⟩
    obtain ⟨b,d⟩ := exists_ne a
    refine ⟨b,?_⟩
    rintro (_|n)
    · rfl
    · simp [correr, luz, e, estrella, d.symm]

theorem imposible [Nontrivial I] (p : Politica I (E I) Bool M) (m : M) :
    ¬ reconoce (estrella I) (luz I) p m := by
  obtain ⟨b,e⟩ := pierde I p m
  exact colision (estrella I) (luz I) p m (by simp) e

theorem minimo :
    Fintype.card (E Bool) = 4 ∧ separa (estrella Bool) (luz Bool) ∧
      ∀ (T : Type) (p : Politica Bool (E Bool) Bool T) (m : T),
        ¬ reconoce (estrella Bool) (luz Bool) p m :=
  ⟨by simp [E], nombres Bool, fun _ => imposible Bool⟩

theorem cubre (V : List (List I)) (h : Injective (datos (estrella I) (luz I) V)) :
    ∀ i : I, ∃ w ∈ V, w.head? = some i := by
  intro i
  by_contra ht
  have he : datos (estrella I) (luz I) V (some none) =
      datos (estrella I) (luz I) V (some (some i)) := by
    refine (datos_iff _ _ _ _ _).mpr ⟨rfl,?_⟩
    intro w hw
    cases w with
    | nil => rfl
    | cons a r =>
      have d : a ≠ i := fun hi => ht ⟨a::r,hw,by rw [hi]; rfl⟩
      simp only [DFA.evalFrom_cons]
      have hv : (estrella I).step (some (some i)) a = some none := by simp [estrella,d]
      rw [hv]
      rfl
  have bad := h he
  cases bad

variable [Fintype I]

theorem inferior (V : List (List I)) (h : Injective (datos (estrella I) (luz I) V)) :
    Fintype.card I ≤ V.length := by
  let L : List I := V.filterMap List.head?
  have eq : L.toFinset = Finset.univ := by
    exact Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr
      (List.mem_filterMap.mpr (cubre I V h i))
  have hi := List.toFinset_card_le L
  rw [eq,Finset.card_univ] at hi
  exact hi.trans (List.length_filterMap_le _ _)

theorem ajustada :
    ∃ V, Injective (datos (estrella I) (luz I) V) ∧
      V.length = Fintype.card (E I) - 2 ∧ V.length = Fintype.card I := by
  have n : Fintype.card (E I) = Fintype.card I + 2 := by simp [E]
  have dos := dos_senales _ _ (nombres I) (by omega)
  obtain ⟨V,h,hV⟩ := reinicios _ _ (nombres I)
  have := inferior I V h
  exact ⟨V,h,by omega,by omega⟩

/- The lower bound also holds when the trials are chosen according to what has been seen and all
outputs of each trial are recorded. -/

omit [DecidableEq I] [Fintype I]

/-- All outputs of one trial, including the initial one. -/
def traza {I X O : Type} (S : DFA I X) (q : X → O) : List I → X → List O
  | [], x => [q x]
  | a::w, x => q x :: traza S q w (S.step x a)

/-- The record of `k` trials from the same origin. Each word is chosen from the initial output and
the earlier records. -/
def historia {I X O : Type} (S : DFA I X) (q : X → O) (σ : O → List (List O) → List I)
    (x : X) : ℕ → List (List O)
  | 0 => []
  | k+1 => historia S q σ x k ++ [traza S q (σ (q x) (historia S q σ x k)) x]

theorem ajustada_adaptativa [DecidableEq I] [Fintype I]
    (σ : Bool → List (List Bool) → List I) (k : ℕ)
    (h : Injective (fun x => (luz I x, historia (estrella I) (luz I) σ x k))) :
    Fintype.card I ≤ k := by
  let x0 : E I := some none
  let W : List (List I) :=
    (List.range k).map fun j => σ false (historia (estrella I) (luz I) σ x0 j)
  have cubierta : ∀ b : I, ∃ w ∈ W, w.head? = some b := by
    intro b
    by_contra ht
    have igual : ∀ j ≤ k, historia (estrella I) (luz I) σ (some (some b)) j =
        historia (estrella I) (luz I) σ x0 j := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have e := ih (by omega)
        have m : σ false (historia (estrella I) (luz I) σ x0 j) ∈ W :=
          List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
        have t : ∀ w ∈ W, traza (estrella I) (luz I) w (some (some b)) =
            traza (estrella I) (luz I) w x0 := by
          intro w hw
          cases w with
          | nil => rfl
          | cons a r =>
            have d : a ≠ b := fun hi => ht ⟨a::r, hw, by rw [hi]; rfl⟩
            have hv : (estrella I).step (some (some b)) a = (estrella I).step x0 a := by
              simp [estrella, x0, d]
            rw [traza, traza, hv]
            rfl
        change historia (estrella I) (luz I) σ (some (some b)) j ++
            [traza (estrella I) (luz I)
              (σ false (historia (estrella I) (luz I) σ (some (some b)) j)) (some (some b))] =
          historia (estrella I) (luz I) σ x0 j ++
            [traza (estrella I) (luz I) (σ false (historia (estrella I) (luz I) σ x0 j)) x0]
        rw [e, t _ m]
    have bad : x0 = some (some b) :=
      h (Prod.ext rfl (igual k le_rfl).symm)
    exact nomatch Option.some.inj bad
  let M : List I := W.filterMap List.head?
  have eq : M.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun b => List.mem_toFinset.mpr
      (List.mem_filterMap.mpr (cubierta b))
  have hi := List.toFinset_card_le M
  rw [eq, Finset.card_univ] at hi
  have long : W.length = k := by simp [W]
  exact hi.trans (long ▸ List.length_filterMap_le _ _)

end OrigenMoore
