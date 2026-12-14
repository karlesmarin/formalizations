/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Cone

/-!
# Count by three lines and sign test

If the kernel of the observation has exactly three projective lines that annul the cubic, with
nonzero coordinates, a bijection is obtained between the strict triangles and the
indistinguishable pairs. There is stability exactly when each triple strictly violates a triangle
inequality.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.ThreeTests
noncomputable section
open scoped ComplexConjugate
open GHUX.Secant

open Filter Set Topology
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {L : X →L[ℝ] Y} {x y h : X}

def collisions (L : X →L[ℝ] Y) : Set (Sym2 X) :=
  {p | ∃ x y, Torus x ∧ Torus y ∧ x ≠ y ∧ L x = L y ∧ p = s(x,y)}

def margin (a : Fin 3 → ℝ) :=
  2*max (a 0) (max (a 1) (a 2)) - (a 0 + a 1 + a 2)

private theorem signs {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ (a+b+c)*(b+c-a)*(c+a-b)*(a+b-c) =
      -t*(2*max a (max b c) - (a+b+c)) := by
  rcases le_total (max b c) a with he|he
  · rw [max_eq_left he]
    obtain ⟨hl,hr⟩ := max_le_iff.mp he
    have hu : 0 < c+a-b := by linarith only [hc,hl]
    have hv : 0 < a+b-c := by linarith only [hb,hr]
    exact ⟨(a+b+c)*(c+a-b)*(a+b-c),by positivity,by ring⟩
  rw [max_eq_right he]
  rcases le_total c b with hd|hd
  · rw [max_eq_left hd] at he ⊢
    have hu : 0 < b+c-a := by linarith only [hc,he]
    have hv : 0 < a+b-c := by linarith only [ha,hd]
    exact ⟨(a+b+c)*(b+c-a)*(a+b-c),by positivity,by ring⟩
  rw [max_eq_right hd] at he ⊢
  have hu : 0 < b+c-a := by linarith only [hb,he]
  have hv : 0 < c+a-b := by linarith only [ha,hd]
  exact ⟨(a+b+c)*(b+c-a)*(c+a-b),by positivity,by ring⟩

theorem lengths {k : ℝ} {a : Fin 3 → ℝ} (hf : full h) (hk : 0 < k)
    (ha : ∀ i, a i = k*‖h i‖) :
    (0 < heron h ↔ margin a < 0) ∧ (heron h < 0 ↔ 0 < margin a) := by
  obtain ⟨t,ht,he⟩ := signs (norm_pos_iff.mpr (hf 0)) (norm_pos_iff.mpr (hf 1))
    (norm_pos_iff.mpr (hf 2))
  have hm : margin a = k*(2*max ‖h 0‖ (max ‖h 1‖ ‖h 2‖) - (‖h 0‖+‖h 1‖+‖h 2‖)) := by
    rw [margin,ha,ha,ha,← mul_max_of_nonneg _ _ hk.le,← mul_max_of_nonneg _ _ hk.le]
    ring
  rw [heron,H,he,hm,neg_mul]
  have hn {p : ℝ} (hp : 0 < p) (z : ℝ) : p*z < 0 ↔ z < 0 := by
    simpa using (mul_lt_mul_iff_right₀ hp : p*z < p*0 ↔ z < 0)
  simp only [neg_pos,neg_neg_iff_pos,hn ht,hn hk,
    mul_pos_iff_of_pos_left ht,mul_pos_iff_of_pos_left hk,and_self]

structure Rays (L : X →L[ℝ] Y) (u : Fin 3 → X) : Prop where
  nz : ∀ i, full (u i)
  active : ∀ i, L (u i) = 0
  flat : ∀ i, cubic (u i) = 0
  apart : ∀ i j (t : ℝ), u i = t • u j → i = j
  all : ∀ z, z ≠ 0 → L z = 0 → cubic z = 0 → ∃ i, ∃ t : ℝ, z = t • u i

variable {u : Fin 3 → X}

namespace Rays

theorem collision_iff (r : Rays L u) (p : Sym2 X) :
    p ∈ collisions L ↔ ∃ i, Chord (u i) p := by
  constructor
  · rintro ⟨x,y,hx,hy,hn,he,rfl⟩
    obtain ⟨i,t,ht⟩ := r.all (x-y) (sub_ne_zero.mpr hn)
      (by rw [map_sub,he,sub_self]) (admissible_chord hx hy hn).1
    exact ⟨i,chord_of_line hx hy hn ht⟩
  · rintro ⟨i,x,y,t,hx,hy,ht,hd,rfl⟩
    refine ⟨x,y,hx,hy,?_,?_,rfl⟩
    · apply sub_ne_zero.mp
      rw [hd]; exact smul_ne_zero (by positivity) (nonzero (r.nz i))
    · apply sub_eq_zero.mp
      rw [← map_sub,hd,map_smul,r.active,smul_zero]

def matching (r : Rays L u) : ↥{i | 0 < heron (u i)} ≃ ↥(collisions L) := by
  let S := {i | 0 < heron (u i)}
  have hh (i : S) : ∃ p, Chord (u i) p := (chord_full (r.nz i) (r.flat i)).mpr i.property
  let f : S → ↥(collisions L) := fun i =>
    ⟨(hh i).choose,(r.collision_iff _).mpr ⟨i,(hh i).choose_spec⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j he
    apply Subtype.ext
    have hz : (hh i).choose = (hh j).choose := congrArg Subtype.val he
    have hi := (hh i).choose_spec
    rw [hz] at hi
    obtain ⟨t,ht⟩ := chord_line hi (hh j).choose_spec
    exact r.apart _ _ t ht
  · intro p
    obtain ⟨i,hi⟩ := (r.collision_iff _).mp p.property
    have hp := (chord_full (r.nz i) (r.flat i)).mp ⟨_,hi⟩
    exact ⟨⟨i,hp⟩,Subtype.ext (chord_unique hp (hh ⟨i,hp⟩).choose_spec hi)⟩

theorem stable_iff (r : Rays L u) : BiLip L ↔ ∀ i, heron (u i) < 0 := by
  rw [bilip_iff]
  constructor
  · intro hk i
    exact lt_of_not_ge fun hh => hk (u i) (nonzero (r.nz i)) ⟨r.flat i,hh⟩ (r.active i)
  · intro ha z hz hh he
    obtain ⟨i,t,rfl⟩ := r.all z hz he hh.1
    have hn : t ≠ 0 := by
      intro ht
      exact hz (by rw [ht,zero_smul])
    apply (not_lt_of_ge hh.2)
    rw [heron_scale]
    exact mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr hn) _) (ha i)

theorem tests (r : Rays L u) {k : ℝ} (hk : 0 < k) {a : Fin 3 → Fin 3 → ℝ}
    (ha : ∀ i j, a i j = k*‖u i j‖) :
    (collisions L).Finite ∧
    (collisions L).ncard = {i | margin (a i) < 0}.ncard ∧
    (BiLip L ↔ ∀ i, 0 < margin (a i)) := by
  have he : {i | 0 < heron (u i)} = {i | margin (a i) < 0} :=
    Set.ext fun i => (lengths (r.nz i) hk (ha i)).1
  refine ⟨?_,?_,?_⟩
  · exact Finite.of_surjective r.matching r.matching.surjective
  · rw [← he]
    exact (Set.ncard_congr' r.matching).symm
  · rw [r.stable_iff]
    exact forall_congr' fun i => (lengths (r.nz i) hk (ha i)).2

end Rays
end
end GHUX.ThreeTests
