/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.PanelMinimo
public import Formalizations.AccionesFinitas.Parejas

/-!
# Number of classes of minimum extensions for binary actions

Finitely many, at least two, commuting and independent switches of order two. We start from the nonempty
parities with any set of two-bit objects that already reconstructs the translations. For all equivariant maps
and finite added families of maximum size four and total at most seven we give a parametrisation without
repetitions. A code consists of a nonempty support of switches and a boolean choice of the type of companion.
Switches are kept fixed, states are renamed and added objects reordered, and empty objects are omitted. No
quotient by automorphisms of the acting group is taken.

## Main results

* `all_labels`: every surjective binary additive reading in finite dimension is the parity of a nonempty
  support.
* `distinct`: an isomorphism of the four-state added object preserves the character.
* `unique_code`: every represented family determines a single code.
* `complete`: with a sufficient panel, forcing the term operations within the budget is equivalent to having
  a unique code.
* `classification`: every code gives a family attaining the bounds, and there are exactly two codes for each
  nonzero character.
-/

@[expose] public section

namespace TiposOptimos

open Aridades CuatroYTres Parejas Finset Function
open scoped Classical

variable {I K H : Type} {D : K → Device I}
variable {d e f : Device I} {a b : V I →+ B}

abbrev Code (I : Type) := Reconstruccion.L I × Bool

theorem code_count [Fintype I] :
    Fintype.card (Code I) = 2 * (2 ^ Fintype.card I - 1) := by
  rw [Fintype.card_prod,Reconstruccion.labels_card,Fintype.card_bool,mul_comm]

theorem onto (u : Reconstruccion.L I) : Surjective (PanelMinimo.eval u) := by
  intro t
  rcases bits t with rfl|rfl
  · exact ⟨0,map_zero _⟩
  · exact Reconstruccion.ev_hits_one u

theorem all_labels [Fintype I] (surj : Surjective a) :
    ∃ u : Reconstruccion.L I, a = PanelMinimo.eval u := by
  let S := univ.filter fun i => a (delta i) = 1
  have form (x : V I) : a x = ∑ i ∈ S, x i := by
    calc
      _ = a (∑ i, if x i = 1 then delta i else 0) := congrArg a (expansion x).symm
      _ = ∑ i ∈ S, x i := by
        unfold S
        rw [map_sum,sum_filter]
        apply sum_congr rfl
        intro i _
        rcases bits (x i) with e|e <;> rcases bits (a (delta i)) with h|h <;> simp [e,h]
  have ne : S ≠ ∅ := by
    obtain ⟨v,hv⟩ := surj 1
    intro q
    rw [form,q,sum_empty] at hv
    exact zero_ne_one hv
  exact ⟨⟨S,ne⟩,AddMonoidHom.ext form⟩

theorem same (d : Device I) : Iso d d :=
  ⟨Equiv.refl _,fun _ _ => rfl⟩

theorem inverse (q : Iso d e) : Iso e d := by
  obtain ⟨u,h⟩ := q
  exact ⟨u.symm,backward h⟩

theorem link (p : Iso d e) (q : Iso e f) : Iso d f := by
  obtain ⟨u,h⟩ := p
  obtain ⟨v,k⟩ := q
  exact ⟨u.trans v,fun i x => (congrArg v (h i x)).trans (k i (u x))⟩

theorem size (p : Iso d e) : count d = count e := by
  obtain ⟨u,_⟩ := p
  exact Fintype.card_congr u

theorem rigid (p : Iso d e) (r : Rigid e.run) : Rigid d.run := by
  obtain ⟨u,h⟩ := p
  intro x v
  apply u.injective
  exact (h v x).trans (r _ v)

theorem character_zero (a : V I →+ B) (v : V I) (x : (four a).X) :
    (four a).run v x = x ↔ a v = 0 := by
  change (x.1+a v,x.2+a v) = ((x.1,x.2) : B × B) ↔ _
  simp

theorem distinct (p : Iso (four a) (four b)) : a = b := by
  obtain ⟨u,h⟩ := p
  apply AddMonoidHom.ext
  intro v
  let x : (four a).X := ((0,0) : B × B)
  have k : a v = 0 ↔ b v = 0 := by
    rw [← character_zero a v x,← character_zero b v (u x),← h v x,u.injective.eq_iff]
  rcases bits (a v) with e|e
  · exact e.trans (k.mp e).symm
  rcases bits (b v) with f|f
  · exact (k.mpr f).trans f.symm
  · exact e.trans f.symm

def second (a : V I →+ B) (r : Bool) : Device I :=
  if r then dots I else threePlus a

theorem flag (surj : Surjective a) (r : Bool) : Rigid (second a r).run ↔ r = true := by
  cases r
  · refine ⟨fun h => ?_,fun h => by contradiction⟩
    obtain ⟨v,hv⟩ := surj 1
    have q := h (some (0 : B)) v
    change some (0 + a v) = some (0 : B) at q
    simp [hv] at q
  · exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩

def Represents (D : K → Device I) (q : Code I) : Prop :=
  ∃ (i k : K), i ≠ k ∧ Cover D i k ∧
   Iso (four (PanelMinimo.eval q.1)) (D i) ∧ Iso (second (PanelMinimo.eval q.1) q.2) (D k)

theorem describes [Fintype I] : Pattern D ↔ ∃ q, Represents D q := by
  constructor
  · rintro ⟨i,k,a,diff,cover,surj,h,p⟩
    obtain ⟨u,rfl⟩ := all_labels surj
    rcases p with t|t
    · exact ⟨(u,false),i,k,diff,cover,h,t⟩
    · exact ⟨(u,true),i,k,diff,cover,h,t⟩
  · rintro ⟨⟨u,r⟩,i,k,diff,cover,h,p⟩
    refine ⟨i,k,PanelMinimo.eval u,diff,cover,onto u,h,?_⟩
    cases r
    · exact Or.inl p
    · exact Or.inr p

theorem four_size (a : V I →+ B) : count (four a) = 4 := (sizes a).1

theorem second_size (a : V I →+ B) (r : Bool) : count (second a r) = 3 := by
  cases r
  · exact (sizes a).2.1
  · exact (show Fintype.card (Fin 3) = 3 by decide +kernel)

theorem indices {i k l : K} (cover : Cover D i k)
    (hi : count (D i) = 4) (hk : count (D k) = 3) :
    (count (D l) = 4 → l = i) ∧ (count (D l) = 3 → l = k) := by
  have c (q : 0 < count (D l)) := cover l (Fintype.card_pos_iff.mp q)
  constructor
  · intro p
    rcases c (by omega) with h|h
    · exact h
    · rw [h,hk] at p
      omega
  · intro p
    rcases c (by omega) with h|h
    · rw [h,hi] at p
      omega
    · exact h

theorem unique_code {p q : Code I} (s : Represents D p) (t : Represents D q) : p = q := by
  obtain ⟨u,r⟩ := p
  obtain ⟨w,z⟩ := q
  obtain ⟨i,k,_,cover,s₁,s₂⟩ := s
  obtain ⟨l,m,_,_,t₁,t₂⟩ := t
  have hi := (size s₁).symm.trans (four_size _)
  have hk := (size s₂).symm.trans (second_size _ _)
  have el := (indices (l := l) cover hi hk).1 ((size t₁).symm.trans (four_size _))
  have em := (indices (l := m) cover hi hk).2 ((size t₂).symm.trans (second_size _ _))
  subst l
  subst m
  have aeq : PanelMinimo.eval u = PanelMinimo.eval w := distinct (link s₁ (inverse t₁))
  have eq : u = w := Reconstruccion.ev_ext (fun v => DFunLike.congr_fun aeq v)
  subst w
  have both : Iso (second (PanelMinimo.eval u) r) (second (PanelMinimo.eval u) z) :=
    link s₂ (inverse t₂)
  have typ : r = true ↔ z = true := by
    rw [← flag (onto u) r,← flag (onto u) z]
    exact ⟨rigid (inverse both),rigid both⟩
  cases r <;> cases z <;> simp_all only [Bool.false_eq_true,iff_true,true_iff]

def prototype (q : Code I) : Bool → Device I
  | false => four (PanelMinimo.eval q.1)
  | true => second (PanelMinimo.eval q.1) q.2

theorem realizes (q : Code I) :
    Represents (prototype q) q ∧ (∀ b, count (prototype q b) ≤ 4) ∧
    ∑ b, count (prototype q b) = 7 := by
  have x : count (prototype q false) = 4 := four_size _
  have y : count (prototype q true) = 3 := second_size _ _
  refine ⟨⟨false,true,Bool.false_ne_true,?_,same _,same _⟩,?_,?_⟩
  · intro l _
    cases l
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (_|_) <;> omega
  · rw [Fintype.sum_bool,x,y]

theorem complete [Nontrivial I] [Fintype I] [Fintype K]
    (P : H → Reconstruccion.Plane I) (h : Reconstruccion.Reconstructs P)
    (sm : ∀ i, count (D i) ≤ 4) (cost : ∑ i, count (D i) ≤ 7) :
    Forces (PanelMinimo.catalog P) D ↔ ∃! q : Code I, Represents D q := by
  have all (a : V I →+ B) (surj : Surjective a) : PanelMinimo.catalog P (single a) := by
    obtain ⟨u,rfl⟩ := all_labels surj
    exact PanelMinimo.lamp P u
  rw [optimal_iff (PanelMinimo.panel P h) all sm cost,describes]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q,hq,fun _ p => unique_code p hq⟩
  · exact ExistsUnique.exists

theorem classification [Nontrivial I] [Fintype I]
    (P : H → Reconstruccion.Plane I) (h : Reconstruccion.Reconstructs P) :
    Fintype.card (Code I) = 2 * (2 ^ Fintype.card I - 1) ∧
    (∀ q : Code I, Represents (prototype q) q ∧
      (∀ i, count (prototype q i) ≤ 4) ∧ ∑ i, count (prototype q i) = 7 ∧
      Forces (PanelMinimo.catalog P) (prototype q)) ∧
    ∀ (T : Type) [Fintype T] (E : T → Device I),
      (∀ i, count (E i) ≤ 4) → (∑ i, count (E i) ≤ 7) →
      (Forces (PanelMinimo.catalog P) E ↔ ∃! q : Code I, Represents E q) := by
  refine ⟨code_count,?_,fun T _ E sm c => complete P h sm c⟩
  intro q
  obtain ⟨s,m,t⟩ := realizes q
  exact ⟨s,m,t,(complete P h m (le_of_eq t)).mpr ⟨q,s,fun _ p => unique_code p s⟩⟩

end TiposOptimos
