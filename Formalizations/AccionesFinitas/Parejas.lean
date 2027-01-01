/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.CuatroYTres

/-!
# Classification of the extensions by four and three states

Let V be the product of at least two copies of the group with two elements. We start from a transitive panel
which already determines the unary operations and contains the coordinate characters and their pairwise sums;
for the final equivalence it also contains every nontrivial one-bit object. All equivariant maps and all
finite arities are admitted. Among finite added families with each object of size at most four and total size
at most seven we classify those forcing a translated projection on every object. The names of the actions are
kept and empty objects are irrelevant.

## Main results

* `twin_forces`: two copies of a one-bit object and three fixed points force the translated projections.
* `obstruction`: the ternary sum extends unless two moving orbits of two points have the same stabiliser in
  some added object.
* `required_arrow`: in the optimal budget a map from the four-point object to the three-point object must
  intervene.
* `companion`: the second object is rigid or adds a fixed point to the same one-bit object.
* `optimal_iff`: necessary and sufficient classification by the two patterns, up to isomorphisms, empty
  objects and order.
-/

@[expose] public section

namespace Parejas

open Aridades CuatroEstados CuatroYTres Finset Function

variable {I J K L X Y : Type} {C : SetOf I}
variable {a : V I →+ B} {d e : Device I} {D : K → Device I}

/- Three fixed points distinguish three groups of odd multiplicity. -/
def dots (I : Type) : Device I where
  X := Fin 3
  run _ z := z
  law := ⟨fun _ => rfl,fun _ _ _ => rfl⟩

def twin (a : V I →+ B) : Bool → Device I
  | false => four a
  | true => dots I

def paint (b : B) : Fin 3 := if b = 0 then 0 else 1

theorem unpaint : Injective paint := by decide +kernel

def parity (z : B × B) : Fin 3 := paint (z.1 + z.2)

theorem invariant (a : V I →+ B) :
    Respects (four a).run (dots I).run parity := by
  intro v z
  change paint ((z.1+a v)+(z.2+a v)) = paint (z.1+z.2)
  rw [add_add_add_comm,twice,add_zero]

variable {F : Family C J} {U : Answers (twin a) J}

theorem components (s : C (single a)) (e : Together (twin a) F U) (x : J → B × B) :
    U false x = (F _ s (fun j => (x j).1),F _ s (fun j => (x j).2)) :=
  Prod.ext ((e.each false).out _ s _ (maps a).1 x) ((e.each false).out _ s _ (maps a).2.1 x)

theorem tests (s : C (single a)) (e : Together (twin a) F U) {S : Finset J} {d : B}
    (law : ∀ x : J → B, F _ s x = d + ∑ j ∈ S, x j) (y : J → Fin 3) (h : Fin 3 → B) :
    h (U true y) = ∑ j ∈ S, h (y j) := by
  apply unpaint
  have t := e.across true true (fun i : Fin 3 => paint (h i)) (fun _ _ => rfl) y
  have p := e.across false true parity (invariant a) (fun j => (0,h (y j)))
  rw [components s e] at p
  simp only [parity,law,sum_const_zero,add_zero,zero_add,← add_assoc,twice] at p
  exact t.trans p.symm

def detects (k x : Fin 3) : B := if x = k then 1 else 0

theorem detected (k x : Fin 3) : detects k x = 1 ↔ x = k := by
  simp [detects]

theorem one_color (s : C (single a)) (e : Together (twin a) F U) {S : Finset J} {d : B}
    (law : ∀ x : J → B, F _ s x = d + ∑ j ∈ S, x j) : S.card ≤ 1 := by
  classical
  by_contra! h
  obtain ⟨i,hi,k,hk,diff⟩ := one_lt_card.mp h
  let y : J → Fin 3 := fun j => if j = i then 0 else if j = k then 1 else 2
  have x₀ : (fun j => detects 0 (y j)) = delta i := by
    funext j
    by_cases q : j = i <;> by_cases r : j = k <;> simp [y,detects,delta,q,r]
  have x₁ : (fun j => detects 1 (y j)) = delta k := by
    funext j
    by_cases q : j = i
    · simp [y,detects,delta,q,diff]
    · by_cases r : j = k
      · simp [y,detects,delta,r,diff.symm]
      · simp [y,detects,delta,q,r]
  have h₀ := tests s e law y (detects 0)
  have h₁ := tests s e law y (detects 1)
  simp only [show ∀ j, detects 0 (y j) = delta i j from congrFun x₀] at h₀
  simp only [show ∀ j, detects 1 (y j) = delta k j from congrFun x₁] at h₁
  rw [show ∑ j ∈ S, delta i j = 1 by simp [delta,hi]] at h₀
  rw [show ∑ j ∈ S, delta k j = 1 by simp [delta,hk]] at h₁
  exact zero_ne_one (((detected 0 _).mp h₀).symm.trans ((detected 1 _).mp h₁))

theorem twin_forces [Nontrivial I] (P : Panel C) (s : C (single a)) : Forces C (twin a) := by
  intro J _ F U e
  obtain ⟨S,v,odd,h⟩ := normal P e.base
  have law (x : J → B) : F _ s x = a v + ∑ j ∈ S, x j := congrFun (h _ s) x
  have le := one_color s e law
  rw [Nat.odd_iff] at odd
  obtain ⟨j,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  have p : ∀ T t (x : J → T.X), F T t x = step T v (x j) := by
    intro T t x
    rw [h]
    simp [affine,step,add_comm]
  refine ⟨j,v,p,?_⟩
  rintro (_|_) x
  · exact (components s e x).trans
      (Prod.ext (p _ s (fun k => (x k).1)) (p _ s (fun k => (x k).2)))
  · change U true x = x j
    apply (detected (x j) _).mp
    exact (tests s e law x (detects (x j))).trans (by rw [sum_singleton]; exact (detected _ _).mpr rfl)

/- Transport to objects with the same states up to renaming. Additional empty objects are allowed. -/
def Iso (d e : Device I) : Prop := ∃ f : d.X ≃ e.X, Respects d.run e.run f

variable {E : L → Device I}

theorem backward {f : d.X ≃ e.X} (h : Respects d.run e.run f) :
    Respects e.run d.run f.symm := by
  intro v x
  apply f.injective
  simp only [Equiv.apply_symm_apply,h v]

theorem compose {Z : Type} {m : V I → X → X} {n : V I → Y → Y}
    {p : V I → Z → Z} {f : X → Y} {g : Y → Z}
    (h : Respects m n f) (k : Respects n p g) : Respects m p (g ∘ f) := by
  intro v x
  simp only [comp_apply,h v,k v]

def pull (f : X ≃ Y) (F : Op J Y) : Op J X := fun x => f.symm (F (f ∘ x))

theorem both {Z W : Type} (f : X ≃ Z) (g : Y ≃ W)
    {r : Op J Z} {t : Op J W} {h : X → Y}
    (p : Comm r t (g ∘ h ∘ f.symm)) : Comm (pull f r) (pull g t) h := by
  intro x
  apply g.injective
  have eq := p (f ∘ x)
  simp only [comp_apply,Equiv.symm_apply_apply] at eq
  simp only [pull,Equiv.apply_symm_apply]
  exact eq

theorem relabel (ok : Forces C D) (idx : K → L)
    (cover : ∀ l, Nonempty (E l).X → ∃ k, idx k = l)
    (same : ∀ k, Iso (D k) (E (idx k))) : Forces C E := by
  choose f hf using same
  intro J _ F G h
  let R : Answers D J := fun k => pull (f k) (G (idx k))
  have mapsR : ∀ i k r, Respects (D i).run (D k).run r → Comm (R i) (R k) r := by
    intro i k r hr
    exact both (f i) (f k) (h.across _ _ _ (compose (compose (backward (hf i)) hr) (hf k)))
  have t : Together D F R := by
    refine ⟨h.base,?_,mapsR⟩
    intro k
    refine ⟨h.base,?_,?_,mapsR k k⟩
    · intro T u g hg x
      apply (f k).injective
      simp only [R,pull,Equiv.apply_symm_apply]
      exact (h.each _).into _ u _ (compose hg (hf k)) x
    · intro T u g hg x
      have q := (h.each _).out _ u _ (compose (backward (hf k)) hg) (f k ∘ x)
      simp only [comp_apply,Equiv.symm_apply_apply] at q
      exact q
  obtain ⟨j,v,p,q⟩ := ok _ _ _ t
  refine ⟨j,v,p,?_⟩
  intro l x
  obtain ⟨k,rfl⟩ := cover l ⟨x j⟩
  have z := congrArg (f k) (q k ((f k).symm ∘ x))
  simp only [R,pull,← comp_assoc,Equiv.self_comp_symm,id_comp,
    Equiv.apply_symm_apply,hf k v,comp_apply] at z
  exact z

def Cover (D : K → Device I) (i k : K) :=
  ∀ l, Nonempty (D l).X → l = i ∨ l = k

theorem at_budget [Nontrivial I] [Fintype K] (P : Panel C) (ok : Forces C D)
    (sm : ∀ i, count (D i) ≤ 4) (budget : ∑ i, count (D i) ≤ 7) :
    ∃ i k, i ≠ k ∧ count (D i) = 4 ∧ count (D k) = 3 ∧ Cover D i k := by
  classical
  obtain ⟨i,k,diff,h⟩ := two_required P ok sm
  have ub (s : Finset K) : ∑ l ∈ s, count (D l) ≤ 7 :=
    le_trans (sum_le_sum_of_subset (subset_univ _)) budget
  have pair := ub {i,k}
  rw [sum_pair diff] at pair
  have c : Cover D i k := by
    intro l y
    by_contra! p
    have q := ub {l,i,k}
    rw [sum_insert (by simp [p.1,p.2]),sum_pair diff] at q
    have hpos : 0 < count (D l) := Fintype.card_pos_iff.mpr y
    omega
  have mi := sm i
  have mk := sm k
  by_cases b : count (D i) = 4
  · exact ⟨i,k,diff,b,by omega,c⟩
  · exact ⟨k,i,diff.symm,by omega,by omega,fun l y => (c l y).symm⟩

/- Two nontrivial orbits can only be identified in a moving orbit if they have the same stabiliser. The
source has at most four points. -/
variable {m : V I → X → X} {n : V I → Y → Y}
variable {x y z : X} {f : X → Y}

def Fold (m : V I → X → X) : Prop :=
  ∃ x y, ¬ Linked m x y ∧ PairAt m x ∧ PairAt m y ∧
    ∀ v, m v x = x ↔ m v y = y

theorem same_kernel (a : Action m) (l : Linked m x y) (v : V I) :
    m v x = x ↔ m v y = y := by
  obtain ⟨u,rfl⟩ := l
  rw [CuatroEstados.swap a]
  exact ⟨fun h => by rw [h],fun h => by
    have q := congrArg (m u) h
    simpa only [cancel a] using q⟩

theorem fixes (a : Action m) (l : Linked m x y) : Fixed m x ↔ Fixed m y :=
  forall_congr' (same_kernel a l)

theorem faithful_pair (h : Respects m n f)
    (pair : PairAt m x) (mobile : ¬ Fixed n (f x)) (v : V I) :
    m v x = x ↔ n v (f x) = f x := by
  refine ⟨fun eq => (h _ _).symm.trans (congrArg f eq),?_⟩
  intro eq
  obtain ⟨u,_,_,cases⟩ := pair
  rcases cases _ ⟨v,rfl⟩ with q|q
  · exact q
  · have lost : f u = f x := by rw [← q,h,eq]
    exfalso
    apply mobile
    intro w
    rw [← h]
    rcases cases _ ⟨w,rfl⟩ with r|r
    · rw [r]
    · rw [r,lost]

theorem collision [Fintype X] (sm : Fintype.card X ≤ 4) (a : Action m)
    (b : Action n) (h : Respects m n f) (sep : ¬ Linked m x y)
    (meet : Linked n (f x) (f y)) (move : ¬ Fixed n (f x)) :
    Fold m ∧ 4 ≤ Fintype.card X := by
  have move' : ¬ Fixed n (f y) := fun p => move ((fixes b meet).mpr p)
  have nx : ¬ Fixed m x := fun p => move (fixed_map h p)
  have ny : ¬ Fixed m y := fun p => move' (fixed_map h p)
  have ⟨_,px,py⟩ := two_pairs sm a sep nx ny
  refine ⟨⟨x,y,sep,px,py,fun v => ?_⟩,four_needed a sep nx ny⟩
  exact (faithful_pair h px move v).trans
    ((same_kernel b meet v).trans (faithful_pair h py move' v).symm)

/- On a single orbit the intrinsic ternary sum is used. For entries from different orbits the first one
suffices, except when there is a collision. -/
noncomputable def lead (m : V I → X → X) : Op (Fin 3) X := by
  classical
  exact fun s => if Linked m (s 0) (s 1) ∧ Linked m (s 0) (s 2)
    then ternary m (s 0) (s 1) (s 2) else s 0

def Separates (m : V I → X → X) (n : V I → Y → Y) (f : X → Y) :=
  ∀ x y, Linked n (f x) (f y) → ¬ Fixed n (f x) → Linked m x y

theorem lead_map (a : Action m) (b : Action n) (h : Respects m n f)
    (ok : Separates m n f) : Comm (lead m) (lead n) f := by
  intro s
  unfold lead
  by_cases p : Linked m (s 0) (s 1) ∧ Linked m (s 0) (s 2)
  · rw [ite_eq_left p,ite_eq_left (And.intro (link_map h p.1) (link_map h p.2))]
    exact orbit_map a b h p.1 p.2
  rw [ite_eq_right p]
  split
  · next q =>
      have fixed : Fixed n (f (s 0)) := by
        by_contra mob
        exact p ⟨ok _ _ q.1 mob,ok _ _ q.2 mob⟩
      exact (on_fixed b (Or.inl fixed)).symm
  · rfl

theorem lead_base (T : Obj I) (surj : Surjective T.e) :
    lead (step T) = affine (univ : Finset (Fin 3)) (0 : V I) T := by
  rw [← on_panel T surj]
  have tr := step_trans T surj
  funext s
  rw [lead,ite_eq_left (And.intro (tr _ _) (tr _ _)),answer,(step_action T).zero]

theorem obstruction [Nontrivial I] (P : Panel C) (good : Forces C D)
    (sm : ∀ i, count (D i) ≤ 4) :
    ∃ i, Fold (D i).run ∧ 4 ≤ count (D i) := by
  by_contra! h
  have sep (i : K) {Y : Type} {n : V I → Y → Y} {f : (D i).X → Y}
      (b : Action n) (q : Respects (D i).run n f) : Separates (D i).run n f := by
    intro x y l mob
    by_contra bad
    obtain ⟨fold,lb⟩ := collision (sm i) (D i).law b q bad l mob
    exact (h i fold).not_ge lb
  have eq (T : Obj I) (t : C T) : triple C 0 T t = lead (step T) :=
    (lead_base T (P.trans _ t)).symm
  apply no_mixture P good 0
  refine ⟨fun i => lead (D i).run, (three P 0).1,?_,?_⟩
  · intro i
    refine ⟨(three P 0).1,?_,?_,?_⟩
    · intro T t f hf
      rw [eq T t]
      exact lead_map (step_action T) (D i).law hf (fun x y _ _ => step_trans T (P.trans _ t) x y)
    · intro T t f hf
      rw [eq T t]
      exact lead_map (D i).law (step_action T) hf (sep i (step_action T) hf)
    · intro f hf
      exact lead_map (D i).law (D i).law hf (sep i (D i).law hf)
  · intro i k f hf
    exact lead_map (D i).law (D k).law hf (sep i (D k).law hf)

/- The action on two points determines a character. Its kernel suffices to recognise the same action on
another orbit. -/
theorem sum_identity (b : Action m) (x : X) (u v : V I) :
    m (u+v) x = x ↔ m v x = m u x := by
  rw [← b.add]
  constructor
  · intro p
    have q := congrArg (m u) p
    rwa [cancel b] at q
  · intro p
    rw [p,cancel b]

theorem character (b : Action m) (p : PairAt m x) :
    ∃ a : V I →+ B, Surjective a ∧ ∀ v, m v x = x ↔ a v = 0 := by
  classical
  obtain ⟨y,⟨w,hw⟩,ne,h⟩ := p
  let c : V I → B := fun v => if m v x = x then 0 else 1
  have plus (u v : V I) : c (u+v) = c u + c v := by
    unfold c
    rw [propext (sum_identity b x u v)]
    rcases h _ ⟨u,rfl⟩ with r|r <;> rcases h _ ⟨v,rfl⟩ with s|s <;>
      simp [r,s,ne,ne.symm,twice]
  have z : c 0 = 0 := by simp [c,b.zero]
  refine ⟨⟨⟨c,z⟩,plus⟩,?_,?_⟩
  · intro t
    rcases bits t with rfl|rfl
    · exact ⟨0,z⟩
    · exact ⟨w,show c w = 1 by simp [c,hw,ne.symm]⟩
  · intro v
    change _ ↔ c v = 0
    simp [c]

theorem encode (b : Action m) (onto : Surjective a)
    (ker : ∀ v, m v x = x ↔ a v = 0) :
    ∃ f : B → X, Injective f ∧ (∀ t, Linked m x (f t)) ∧ Respects (step (single a)) m f := by
  classical
  choose v hv using onto
  let c : B → X := fun t => m (v t) x
  have eq (u w : V I) : m u x = m w x ↔ a u = a w := by
    rw [← sum_identity b,ker,map_add]
    constructor
    · intro p
      have q := congrArg (fun z => z + a w) p
      simp only [add_comm (a w) (a u),add_assoc,twice,add_zero,zero_add] at q
      exact q
    · intro p
      rw [p,twice]
  refine ⟨c,?_,fun t => ⟨v t,rfl⟩,?_⟩
  · intro i j h
    simpa only [hv] using (eq _ _).mp h
  · intro u
    change ∀ t : B, m (v (t+a u)) x = m u (m (v t) x)
    intro t
    rw [b.add,eq,map_add,hv,hv,add_comm]

theorem decode : ∀ s t : B × B, s.1 = t.1 → (s.1 = s.2 ↔ t.1 = t.2) → s = t := by
  decide +kernel

theorem square (d : Device I) (size : count d = 4) (p : Fold d.run) :
    ∃ a : V I →+ B, Surjective a ∧ Iso (four a) d := by
  obtain ⟨x,y,sep,px,py,ker⟩ := p
  obtain ⟨a,onto,kx⟩ := character d.law px
  obtain ⟨f,fi,fl,fr⟩ := encode d.law onto kx
  obtain ⟨g,gi,gl,gr⟩ := encode d.law onto (x := y) (fun v => (ker v).symm.trans (kx v))
  have apart (u v : B) : f u ≠ g v := by
    intro q
    have l := fl u
    rw [q] at l
    exact sep (chain d.law l (rev d.law (gl v)))
  let r : B × B → d.X := fun z => if z.1 = z.2 then f z.1 else g z.1
  have inj : Injective r := by
    intro s t p
    unfold r at p
    split_ifs at p with h k k
    · exact decode _ _ (fi p) (iff_of_true h k)
    · exact False.elim (apart _ _ p)
    · exact False.elim (apart _ _ p.symm)
    · exact decode _ _ (gi p) (iff_of_false h k)
  have bij : Bijective r := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨inj,(show Fintype.card (B × B) = 4 by decide +kernel).trans size.symm⟩
  refine ⟨a,onto,Equiv.ofBijective r bij,?_⟩
  intro v
  change ∀ z : B × B, r (z.1+a v,z.2+a v) = d.run v (r z)
  intro z
  simp only [r,add_left_inj]
  split
  · exact fr v z.1
  · exact gr v z.1

/- If the terms are recovered, some arrow from the four-point object to the three-point object must
intervene. A constant map cannot be that arrow. -/
def Breaks (d e : Device I) :=
  ∃ g : d.X → e.X, Respects d.run e.run g ∧ ∃ x y z,
    g (ternary d.run x y z) ≠ ternary e.run (g x) (g y) (g z)

theorem required_arrow [Nontrivial I] (P : Panel C) (ok : Forces C D)
    (sm : ∀ l, count (D l) ≤ 4) {i k : K} (cover : Cover D i k)
    (three : count (D k) = 3) : Breaks (D i) (D k) := by
  by_contra no
  apply no_mixture P ok 0
  refine ⟨fun l => answer (D l).run 0,(Aridades.three P 0).1,
    fun l => four_states P (sm l) (D l).law 0,?_⟩
  intro u w f hf
  apply transfer hf
  intro x y z
  by_cases same : u = w
  · subst w
    exact maintain (sm u) (D u).law (D u).law hf Or.inl x y z
  rcases cover u ⟨x⟩ with rfl|rfl
  · rcases cover w ⟨f x⟩ with h|rfl
    · exact False.elim (same h.symm)
    · exact of_not_not (fun ne => no ⟨f,hf,x,y,z,ne⟩)
  · exact small_source (sm u) (D u).law (fun _ => le_of_eq three) (D w).law hf x y z

theorem last_point [Fintype X] (sz : Fintype.card X = 3) {x y z w : X}
    (diff : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (wx : w ≠ x) (wy : w ≠ y) : z = w := by
  classical
  by_contra ne
  have bound := card_le_univ ({z,w,x,y} : Finset X)
  rw [sz,card_insert_of_notMem (by simp [ne,zx,zy]),
    card_insert_of_notMem (by simp [wx,wy]),card_pair diff] at bound
  omega

theorem one_fixed [Fintype X] (size : Fintype.card X = 3) (a : Action m)
    (active : ¬ Rigid m) (p : Fixed m x) (q : Fixed m y) : x = y := by
  obtain ⟨u,n⟩ := not_forall.mp active
  obtain ⟨v,l,diff⟩ := other n
  have r : ¬ Fixed m v := fun f => n ((fixes a l).mpr f)
  apply last_point size diff
  · rintro rfl
    exact n p
  · rintro rfl
    exact r p
  · rintro rfl
    exact n q
  · rintro rfl
    exact r q

theorem reaches (size : count e = 3) (p : Breaks d e) (h : ¬ Rigid e.run) :
    ∃ g : d.X → e.X, Respects d.run e.run g ∧ ∃ x, ¬ Fixed e.run (g x) := by
  obtain ⟨g,hg,x,y,z,fail⟩ := p
  refine ⟨g,hg,?_⟩
  by_contra! fixed
  apply fail
  rw [on_fixed e.law (Or.inl (fixed x))]
  exact one_fixed size e.law h (fixed _) (fixed _)

theorem match_three (sz : count e = 3) {f : B → e.X} (inj : Injective f)
    (h : Respects (step (single a)) e.run f) : Iso (threePlus a) e := by
  have two : Fintype.card B = 2 := by decide +kernel
  have no : ¬ Surjective f := by
    intro onto
    have le := Fintype.card_le_of_surjective f onto
    rw [two,show Fintype.card e.X = 3 from sz] at le
    omega
  obtain ⟨z,out⟩ := not_forall.mp no
  have rest (i : B) : z ≠ f i := fun p => out ⟨i,p.symm⟩
  have stable : Fixed e.run z := by
    intro v
    have r (i : B) : e.run v z ≠ f i := by
      intro q
      apply rest (i + a v)
      rw [← cancel e.law v z,q]
      exact (h v i).symm
    exact last_point sz (inj.ne zero_ne_one) (r _) (r _) (rest _) (rest _)
  let g : Option B → e.X := fun o => o.elim z f
  have bij : Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,(show Fintype.card (Option B) = 3 by decide +kernel).trans sz.symm⟩
    rintro (_|i) (_|j) q
    · rfl
    · exact False.elim (rest j q)
    · exact False.elim (rest i q.symm)
    · exact congrArg some (inj q)
  refine ⟨Equiv.ofBijective g bij,?_⟩
  intro v
  change ∀ t : Option B, g (Option.map (· + a v) t) = e.run v (g t)
  rintro (_|i)
  · exact (stable v).symm
  · exact h v i

theorem companion (sz : count e = 3) (q : Iso (four a) d) (p : Breaks d e) :
    Iso (threePlus a) e ∨ Iso (dots I) e := by
  by_cases r : Rigid e.run
  · right
    have eq : Fintype.card (dots I).X = Fintype.card e.X :=
      (show Fintype.card (Fin 3) = 3 by decide +kernel).trans sz.symm
    exact ⟨Fintype.equivOfCardEq eq,fun v x => (r _ v).symm⟩
  left
  obtain ⟨g,hg,x,mob⟩ := reaches sz p r
  obtain ⟨u,hu⟩ := q
  obtain ⟨z,hz⟩ := u.surjective x
  let c : B → B × B := fun i => (z.1+i,z.2+i)
  have hc : Respects (step (single a)) (four a).run c := by
    intro v
    change ∀ i : B, (z.1+(i+a v),z.2+(i+a v)) = (z.1+i+a v,z.2+i+a v)
    simp only [add_assoc,implies_true]
  let f : B → e.X := g ∘ u ∘ c
  have hf : Respects (step (single a)) e.run f := compose (compose hc hu) hg
  have eq : f 0 = g x := by
    change g (u (z.1+0,z.2+0)) = g x
    rw [add_zero,add_zero]
    exact congrArg g hz
  have sep : f 0 ≠ f 1 := by
    intro same
    apply mob
    intro v
    rw [← eq]
    refine (hf v 0).symm.trans ?_
    rcases bits (step (single a) v 0) with h|h
    · exact congrArg f h
    · exact (congrArg f h).trans same.symm
  apply match_three sz _ hf
  intro i j
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl
  · exact fun _ => rfl
  · exact fun h => False.elim (sep h)
  · exact fun h => False.elim (sep h.symm)
  · exact fun _ => rfl

/-- Empty objects are omitted. The two types keep the names of the elements of V. The isomorphism may only
change the states of each object. -/
def Pattern (D : K → Device I) :=
  ∃ (i k : K) (a : V I →+ B), i ≠ k ∧ Cover D i k ∧ Surjective a ∧
    Iso (four a) (D i) ∧ (Iso (threePlus a) (D k) ∨ Iso (dots I) (D k))

theorem necessary [Nontrivial I] [Fintype K] (P : Panel C) (ok : Forces C D)
    (sm : ∀ i, count (D i) ≤ 4) (budget : ∑ i, count (D i) ≤ 7) : Pattern D := by
  obtain ⟨i,k,diff,hi,hk,cover⟩ := at_budget P ok sm budget
  obtain ⟨l,fold,lb⟩ := obstruction P ok sm
  have pos : 0 < Fintype.card (D l).X := lt_of_lt_of_le (by decide : 0 < 4) lb
  have eq : l = i := by
    rcases cover _ (Fintype.card_pos_iff.mp pos) with h|h
    · exact h
    · rw [h,hk] at lb
      omega
  subst l
  obtain ⟨a,onto,q⟩ := square (D i) hi fold
  exact ⟨i,k,a,diff,cover,onto,q,companion hk q (required_arrow P ok sm cover hk)⟩

theorem sufficient [Nontrivial I] (P : Panel C)
    (all : ∀ a : V I →+ B, Surjective a → C (single a))
    (p : Pattern D) : Forces C D := by
  obtain ⟨i,k,a,_,cover,onto,q,t⟩ := p
  let idx : Bool → K := fun b => if b then k else i
  have full : ∀ l, Nonempty (D l).X → ∃ b, idx b = l := by
    intro l y
    rcases cover l y with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  rcases t with p|p
  · apply relabel (blocks P (all a onto)) idx full
    rintro (_|_)
    · exact q
    · exact p
  · apply relabel (twin_forces P (all a onto)) idx full
    rintro (_|_)
    · exact q
    · exact p

theorem optimal_iff [Nontrivial I] [Fintype K] (P : Panel C)
    (all : ∀ a : V I →+ B, Surjective a → C (single a))
    (sm : ∀ i, count (D i) ≤ 4) (budget : ∑ i, count (D i) ≤ 7) :
    Forces C D ↔ Pattern D :=
  ⟨fun h => necessary P h sm budget,sufficient P all⟩

end Parejas
