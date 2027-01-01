/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.TiposOptimos

/-!
# Classification of the optimal five-state additions

Actions of an elementary binary group. If every initial object is transitive and the panel contains the
coordinate characters and their pairwise sums and already reconstructs the unary operations, then an added
object of five points forcing the terms consists of two isomorphic orbits of two states and a fixed point. The
converse uses the one-bit action of the character. The classification is in finite dimension, with the one-bit
and two-bit objects, fixed switches and all maps preserving the actions. Change of basis is not counted and
several added objects are not considered.

## Main results

* `first_pair`: two distinct moving orbits among five points are pairs.
* `forced_fold`: necessity follows by testing the ternary operation on one orbit and the first entry on mixed
  triples.
* `form`: the action consists of two isomorphic pairs and a fixed point.
* `works`: over a panel with the corresponding binary reading, adding the concrete action suffices.
* `single_classification`: one class for each nonempty support, with existence, uniqueness and count.
-/

@[expose] public section

namespace CincoOptimos

open Aridades CuatroEstados CuatroYTres Parejas Finset Function
open scoped Classical

variable {I X Y H : Type} {m : V I → X → X} {n : V I → Y → Y}
variable {x y : X} {f : X → Y} {a b : V I →+ B}
variable {C : SetOf I} {d : Device I}

/-- Two disjoint moving orbits on at most five points each have size two.
A third point in the first orbit would give a fourth by translation. -/
theorem first_pair [Fintype X] (sm : Fintype.card X ≤ 5) (p : Action m)
    (sep : ¬ Linked m x y) (hx : ¬ Fixed m x) (hy : ¬ Fixed m y) :
    PairAt m x := by
  obtain ⟨u,hu,xu⟩ := other hx
  obtain ⟨v,hv,yv⟩ := other hy
  refine ⟨u,hu,xu,?_⟩
  intro z hz
  by_contra! h
  obtain ⟨r,rfl⟩ := hu
  let w := m r z
  have hw : Linked m x w := chain p hz ⟨r,rfl⟩
  have wx : w ≠ x := by
    intro e
    have q := congrArg (m r) e
    exact h.2 (by simpa only [w,cancel p] using q)
  have wu : w ≠ m r x := by
    intro e
    have q := congrArg (m r) e
    exact h.1 (by simpa only [w,cancel p] using q)
  have wz : w ≠ z := fun e => xu ((same_kernel p hz r).mpr e).symm
  have apart {i j : X} (l : Linked m x i) (q : Linked m y j) : i ≠ j := by
    rintro rfl
    exact sep (chain p l (rev p q))
  have hl : Linked m x (m r x) := ⟨r,rfl⟩
  have ax := again p x
  have ay := again p y
  have bound : ({w,z,x,m r x,y,v} : Finset X).card ≤ 5 := (card_le_univ _).trans sm
  simp [card_insert_of_notMem,wx,wu,wz,h.1,h.2,xu,
    apart hw ay,apart hw hv,apart hz ay,apart hz hv,apart ax ay,apart ax hv,
    apart hl ay,apart hl hv,yv] at bound

theorem fold_five [Fintype X] (sm : Fintype.card X ≤ 5) (p : Action m)
    (r : Action n) (h : Respects m n f) (sep : ¬ Linked m x y)
    (meet : Linked n (f x) (f y)) (move : ¬ Fixed n (f x)) : Fold m := by
  have move' : ¬ Fixed n (f y) := fun q => move ((fixes r meet).mpr q)
  have nx : ¬ Fixed m x := fun q => move (fixed_map h q)
  have ny : ¬ Fixed m y := fun q => move' (fixed_map h q)
  have px := first_pair sm p sep nx ny
  have py := first_pair sm p (fun l => sep (rev p l)) ny nx
  refine ⟨x,y,sep,px,py,fun v => ?_⟩
  exact (faithful_pair h px move v).trans
    ((same_kernel r meet v).trans (faithful_pair h py move' v).symm)

def Alone (C : SetOf I) (d : Device I) : Prop := Forces C (fun _ : Unit => d)

theorem forced_fold [Nontrivial I] (P : Panel C) (ok : Alone C d)
    (sm : count d ≤ 5) : Fold d.run := by
  by_contra hf
  have sep {Y : Type} {n : V I → Y → Y} {g : d.X → Y}
      (b : Action n) (h : Respects d.run n g) : Separates d.run n g := by
    intro x y l mob
    by_contra bad
    exact hf (fold_five sm d.law b h bad l mob)
  have eq (T : Obj I) (t : C T) : triple C 0 T t = lead (step T) :=
    (lead_base T (P.trans _ t)).symm
  have endo (g : d.X → d.X) (h : Respects d.run d.run g) :
      Comm (lead d.run) (lead d.run) g := lead_map d.law d.law h (sep d.law h)
  apply no_mixture P ok 0
  refine ⟨fun _ => lead d.run, (three P 0).1,?_,fun _ _ => endo⟩
  intro _
  refine ⟨(three P 0).1,?_,?_,endo⟩
  · intro T t g hg
    rw [eq T t]
    exact lead_map (step_action T) d.law hg (fun x y _ _ => step_trans T (P.trans _ t) x y)
  · intro T t g hg
    rw [eq T t]
    exact lead_map d.law (step_action T) hg (sep (step_action T) hg)

def five (a : V I →+ B) : Device I where
  X := CincoEstados.W
  run := CincoEstados.act a
  law := ⟨(CincoEstados.action a).1,(CincoEstados.action a).2⟩

/-- The extra point must stay outside the invariant four-point image. -/
theorem one_more (sz : count d = 5) {g : B × B → d.X} (inj : Injective g)
    (comm : ∀ (v : V I) (z : B × B), g (z.1 + a v,z.2 + a v) = d.run v (g z)) :
    Iso (five a) d := by
  have missing : ¬ Surjective g := by
    intro onto
    have e : count d ≤ 4 := (Fintype.card_le_of_surjective g onto).trans
      (show Fintype.card (B × B) ≤ 4 by decide +kernel)
    omega
  unfold Surjective at missing
  obtain ⟨w, hw⟩ := not_forall.mp missing
  let ext : CincoEstados.W → d.X := fun z => z.elim w g
  have inject : Injective ext := by
    rintro (_|s) (_|t) h
    · rfl
    · exact False.elim (hw ⟨t,h.symm⟩)
    · exact False.elim (hw ⟨s,h⟩)
    · exact congrArg some (inj h)
  have bij : Bijective ext :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inject,CincoEstados.size.trans sz.symm⟩
  have fixed (v : V I) : w = d.run v w := by
    obtain ⟨_|z,hz⟩ := bij.2 (d.run v w)
    · exact hz
    · have eq : g z = d.run v w := hz
      apply False.elim
      apply hw
      refine ⟨(z.1+a v,z.2+a v),?_⟩
      rw [comm,eq,cancel d.law]
  refine ⟨Equiv.ofBijective ext bij,?_⟩
  intro v
  change ∀ z, ext (CincoEstados.act a v z) = d.run v (ext z)
  rintro (_|z)
  · exact fixed v
  · exact comm v z

theorem form (sz : count d = 5) (p : Fold d.run) :
    ∃ a : V I →+ B, Surjective a ∧ Iso (five a) d := by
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
  refine ⟨a,onto,one_more sz inj ?_⟩
  intro v z
  simp only [r,add_left_inj]
  split
  · exact fr v z.1
  · exact gr v z.1

theorem works [Nontrivial I] (P : Panel C) (h : C (single a)) :
    Alone C (five a) := by
  intro J _ F G ok
  have ex : CincoEstados.Extra F (CincoEstados.act a) (G ()) := ok.each ()
  obtain ⟨j,v,p,q⟩ := (CincoEstados.five_states P h).mp ex
  exact ⟨j,v,p,fun _ => q⟩

theorem across (p : Alone C (five a)) (e : Iso (five a) d) : Alone C d :=
  relabel p id (fun l _ => ⟨l,rfl⟩) (fun _ => e)

theorem kernel (a : V I →+ B) (v : V I) :
    (∀ x, (five a).run v x = x) ↔ a v = 0 := by
  constructor
  · intro h
    have e : (0 + a v,0 + a v) = ((0,0) : B × B) :=
      Option.some.inj (h (some ((0,0) : B × B)))
    simpa using congrArg Prod.fst e
  · intro h
    change ∀ x, CincoEstados.act a v x = x
    rintro (_|⟨u,w⟩)
    · rfl
    · simp [CincoEstados.act,h]

theorem same_character (iso : Iso (five a) (five b)) : a = b := by
  obtain ⟨e,h⟩ := iso
  apply AddMonoidHom.ext
  intro v
  have k : a v = 0 ↔ b v = 0 := by
    rw [← kernel,← kernel]
    constructor
    · intro p y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [← h,p]
    · intro p x
      exact e.injective ((h v x).trans (p (e x)))
  rcases bits (a v) with e|e
  · exact e.trans (k.mp e).symm
  rcases bits (b v) with f|f
  · exact (k.mpr f).trans f.symm
  · exact e.trans f.symm

def prototype (u : Reconstruccion.L I) := five (PanelMinimo.eval u)

theorem unique_label {u w : Reconstruccion.L I} (p : Iso (prototype u) d)
    (q : Iso (prototype w) d) : u = w := by
  have eq : PanelMinimo.eval u = PanelMinimo.eval w :=
    same_character (TiposOptimos.link p (TiposOptimos.inverse q))
  exact Reconstruccion.ev_ext (fun v => DFunLike.congr_fun eq v)

theorem exactly [Nontrivial I] [Fintype I] (P : H → Reconstruccion.Plane I)
    (h : Reconstruccion.Reconstructs P) (sz : count d = 5) :
    Alone (PanelMinimo.catalog P) d ↔ ∃! u, Iso (prototype u) d := by
  have base := PanelMinimo.panel P h
  constructor
  · intro ok
    obtain ⟨a,onto,p⟩ := form sz (forced_fold base ok sz.le)
    obtain ⟨u,rfl⟩ := TiposOptimos.all_labels onto
    exact ⟨u,p,fun _ q => unique_label q p⟩
  · rintro ⟨u,p,_⟩
    exact across (works base (PanelMinimo.lamp P u)) p

theorem single_classification [Nontrivial I] [Fintype I]
    (P : H → Reconstruccion.Plane I) (h : Reconstruccion.Reconstructs P) :
    Fintype.card (Reconstruccion.L I) = 2 ^ Fintype.card I - 1 ∧
    (∀ u : Reconstruccion.L I, count (prototype u) = 5 ∧
       Alone (PanelMinimo.catalog P) (prototype u)) ∧
    ∀ e : Device I, count e = 5 →
      (Alone (PanelMinimo.catalog P) e ↔ ∃! u, Iso (prototype u) e) := by
  refine ⟨Reconstruccion.labels_card,?_,fun _ sz => exactly P h sz⟩
  intro u
  exact ⟨CincoEstados.size,works (PanelMinimo.panel P h) (PanelMinimo.lamp P u)⟩

end CincoOptimos
