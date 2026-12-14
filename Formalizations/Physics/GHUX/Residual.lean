/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# How much breaking of X suffices to annul the character defect

Formalizes `th:restoX` by means of the integral quotient of the weak orbits. Two weights are
identified exactly by the common shift and the multiple of (0,0,2,3) fixed by the residual charge.
The two local groups contribute their orbit sums, counted without repetitions.

If h divides six, every class of the quotient vanishes. In the opposite case a Vandermonde
alternant in integer residues detects the triplet for each positive number of families. The
criterion only treats virtual characters and not the realization of the spectrum with physical
multiplicities.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Residual

/-- Order of the primitive character on the residual generator. -/
def ell (h : ℕ) := h / Nat.gcd h 3

private theorem residue_iff {h : ℕ} (hh : 0 < h) (p : ℤ) :
    (h : ℤ) ∣ 3*p ↔ (ell h : ℤ) ∣ p := by
  let d := Nat.gcd h 3
  have hd : 0 < d := Nat.gcd_pos_of_pos_left 3 hh
  have hd₁ : d * ell h = h := Nat.mul_div_cancel' (Nat.gcd_dvd_left h 3)
  have hd₂ : d * (3/d) = 3 := Nat.mul_div_cancel' (Nat.gcd_dvd_right h 3)
  have cop : Nat.Coprime (ell h) (3/d) := Nat.coprime_div_gcd_div_gcd hd
  rw [Int.natCast_dvd, Int.natCast_dvd,Int.natAbs_mul]
  change h ∣ 3*p.natAbs ↔ ell h ∣ p.natAbs
  constructor
  · intro hn
    apply cop.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rw [hd₁, ← mul_assoc,hd₂]
    exact hn
  · intro hn
    have H := Nat.mul_dvd_mul_left d (dvd_mul_of_dvd_right hn (3/d))
    rwa [hd₁,← mul_assoc,hd₂] at H

/-- The three charges of the difference of weights characterize the translations of the
restriction lattice, also with negative components. -/
theorem weight_lattice {h : ℕ} (hh : 0 < h) (x y z w : ℤ) :
    (x-y=0 ∧ -(x+y+z+w)+7*z-3*w=0 ∧ (h:ℤ) ∣ x+y+z+w-4*z) ↔
    ∃ a k : ℤ, x=a ∧ y=a ∧ z=a+2*ell h*k ∧ w=a+3*ell h*k := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have H : x+y+z+w-4*z = 3*(z-w) := by omega
    rw [H,residue_iff hh] at h₃
    obtain ⟨k,hk⟩ := h₃
    refine ⟨x,-k,rfl,by omega,?_,?_⟩ <;> rw [mul_neg, mul_assoc,← hk] <;> omega
  · rintro ⟨a,k,hx,hy,hz,hw⟩
    subst x y z w
    refine ⟨by ring,by ring,?_⟩
    rw [show a+a+(a+2*(ell h:ℤ)*k)+(a+3*(ell h:ℤ)*k)-4*(a+2*(ell h:ℤ)*k)
      = 3*((ell h:ℤ)*(-k)) by ring,residue_iff hh]
    exact dvd_mul_right _ _

private theorem ell_cases {h : ℕ} (hh : 0 < h) : ell h ≤ 2 ↔ h ∣ 6 := by
  have hd : Nat.gcd h 3 ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right h 3)
  have hp : 0 < Nat.gcd h 3 := Nat.gcd_pos_of_pos_left 3 hh
  have hm : ell h * Nat.gcd h 3 = h := Nat.div_mul_cancel (Nat.gcd_dvd_left h 3)
  by_cases hu : h ≤ 6
  · interval_cases h <;> decide
  · have H : ¬ell h ≤ 2 := by
      intro he
      have := Nat.mul_le_mul he hd
      omega
    exact iff_of_false H (fun x => hu (Nat.le_of_dvd (by decide) x))

/-- Weak orbit sums, before imposing the relations of the torus. -/
abbrev Virtual := FreeAbelianGroup (ℤ × ℤ × ℤ × ℤ)

def orbit (x y z w : ℤ) : Virtual := FreeAbelianGroup.of (x,y,z,w)

/-- The initial relations are those of the weak orbit and the two translations of the lattice.
Then the orbits of the two local groups are added. Each distinct weight appears only once. -/
inductive Rel (n : ℤ) : Virtual → Prop where
  | weak (x y z w : ℤ) : Rel n (orbit x y z w - orbit y x z w)
  | diag (x y z w k : ℤ) : Rel n (orbit x y z w - orbit (x+k) (y+k) (z+k) (w+k))
  | period (x y z w k : ℤ) : Rel n (orbit x y z w - orbit x y (z+2*n*k) (w+3*n*k))
  | equal (x y z : ℤ) : Rel n (orbit x y z z)
  | swap (x y z w : ℤ) (_ : z ≠ w) : Rel n (orbit x y z w + orbit x y w z)
  | single (x w : ℤ) : Rel n (orbit x x x w)
  | double (x z w : ℤ) (_ : x ≠ z) : Rel n (orbit x x z w + orbit x z x w)
  | triple (x y z w : ℤ) (_ : x ≠ y) (_ : x ≠ z) (_ : y ≠ z) :
      Rel n (orbit x y z w + orbit x z y w + orbit y z x w)

/-- Preimage of the group of local virtual characters. -/
def locals (n : ℤ) : AddSubgroup Virtual := AddSubgroup.closure {q | Rel n q}

def v (n x y z w : ℤ) := QuotientAddGroup.mk' (locals n) (orbit x y z w)

variable {n : ℤ}

private theorem zero_rel {p : Virtual} (h : Rel n p) :
    QuotientAddGroup.mk' (locals n) p = 0 :=
  (QuotientAddGroup.eq_zero_iff p).mpr (AddSubgroup.subset_closure h)

private theorem weak (n x y z w : ℤ) : v n x y z w = v n y x z w := by
  have h := zero_rel (Rel.weak (n:=n) x y z w)
  rw [map_sub,sub_eq_zero] at h
  exact h

private theorem period (n x y z w k : ℤ) :
    v n x y z w = v n x y (z+2*n*k) (w+3*n*k) := by
  have h := zero_rel (Rel.period (n:=n) x y z w k)
  rw [map_sub,sub_eq_zero] at h
  exact h

private theorem swap (n x y z w : ℤ) : v n x y z w = -v n x y w z := by
  by_cases he : z = w
  · subst w
    have h : v n x y z z = 0 := zero_rel (.equal x y z)
    rw [h,neg_zero]
  have h := zero_rel (Rel.swap (n:=n) x y z w he)
  rw [map_add,add_eq_zero_iff_eq_neg] at h
  exact h

private theorem balanced (n x y z w k : ℤ) :
    v n x y z w = v n x y (z+n*k) (w-n*k) := by
  rw [swap,period n x y w z k,swap n x y (w+2*n*k) (z+3*n*k),neg_neg,
    period n x y (z+3*n*k) (w+2*n*k) (-k)]
  congr 1 <;> ring

private theorem aligned (x y z w k : ℤ) (h : z-w=n*k) : v n x y z w = 0 := by
  rw [period n x y z w k,show z+2*n*k=w+3*n*k by linear_combination h]
  exact zero_rel (.equal _ _ _)

private theorem same (x y z w : ℤ) (h : z%2 = w%2) : v 2 x y z w = 0 :=
  aligned x y z w ((z-w)/2) (by omega)

private theorem repeated {x z w : ℤ} (h : x%2=w%2) : v 2 x x z w = 0 := by
  by_cases hx : x = z
  · subst z; exact zero_rel (.single _ _)
  have he := zero_rel (Rel.double (n:=2) x z w hx)
  rw [map_add] at he
  change v 2 x x z w + v 2 x z x w = 0 at he
  rwa [same x z x w h, add_zero] at he

private theorem matching {x y z w : ℤ} (hx : x%2 = w%2) (hy : y%2 = w%2) :
    v 2 x y z w = 0 := by
  by_cases h : z%2 = w%2
  · exact same x y z w h
  by_cases he : x = y
  · subst y; exact repeated hx
  have h₁ : x ≠ z := by omega
  have h₂ : y ≠ z := by omega
  have E := zero_rel (Rel.triple (n:=2) x y z w he h₁ h₂)
  rw [map_add,map_add] at E
  change v 2 x y z w + v 2 x z y w + v 2 y z x w = 0 at E
  rwa [same x z y w hy,same y z x w hx,add_zero,add_zero] at E

private theorem split_parity {x y z w : ℤ} (hx : x%2=z%2) (hy : y%2=w%2) :
    v 2 x y z w = 0 := by
  let k := (x-z)/2
  have he : z+2*k=x := by unfold k; omega
  rw [balanced 2 x y z w k,he]
  by_cases h : x = y
  · subst y; exact same x x x _ (by omega)
  have E := zero_rel (Rel.double (n:=2) x y (w-2*k) h)
  rw [map_add] at E
  change v 2 x x y (w-2*k) + v 2 x y x (w-2*k) = 0 at E
  rwa [same x x y _ (by omega),zero_add] at E

private theorem all_two (x y z w : ℤ) : v 2 x y z w = 0 := by
  by_cases h : z%2=w%2
  · exact same x y z w h
  by_cases hx : x%2=w%2
  · by_cases hy : y%2=w%2
    · exact matching hx hy
    · rw [weak]; exact split_parity (by omega) hx
  by_cases hy : y%2=w%2
  · exact split_parity (by omega) hy
  rw [swap,matching (by omega) (by omega),neg_zero]

/-- T3, sufficiency. The kernel includes all the weak virtual characters if h divides six, not
only the character of the table. -/
theorem all_virtual {h : ℕ} (hh : 0 < h) (hd : h ∣ 6) (p : Virtual) :
    p ∈ locals (ell h) := by
  have hlo : 0 < ell h := Nat.div_pos (Nat.le_of_dvd hh (Nat.gcd_dvd_left h 3))
    (Nat.gcd_pos_of_pos_left 3 hh)
  have hhi := (ell_cases hh).mpr hd
  induction p using FreeAbelianGroup.induction_on with
  | zero => exact AddSubgroup.zero_mem _
  | of a =>
    obtain ⟨x,y,z,w⟩ := a
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change v (ell h) x y z w = 0
    rcases (show (ell h:ℤ)=1 ∨ (ell h:ℤ)=2 by omega) with he|he
    · rw [he]; exact aligned x y z w (z-w) (one_mul _).symm
    · rw [he]; exact all_two x y z w
  | neg _ ih => exact AddSubgroup.neg_mem _ ih
  | add _ _ h₁ h₂ => exact AddSubgroup.add_mem _ h₁ h₂

/-- Integer alternant in the three residues relative to the first entry. -/
def alt (n x y z w : ℤ) : ℤ :=
  let u := (y-x)%n
  let v' := (z-x)%n
  let t := (w-x)%n
  (v'-u)*(t-u)*(t-v')

private theorem alt23 (n x y z w : ℤ) : alt n x z y w = -alt n x y z w := by
  unfold alt; ring

private theorem alt34 (n x y z w : ℤ) : alt n x y w z = -alt n x y z w := by
  unfold alt; ring

private theorem alt_diag (n x y z w k : ℤ) :
    alt n (x+k) (y+k) (z+k) (w+k) = alt n x y z w := by
  simp only [alt,add_sub_add_right_eq_sub]

private theorem alt_period (n x y z w k : ℤ) :
    alt n x y (z+2*n*k) (w+3*n*k) = alt n x y z w := by
  unfold alt
  rw [show z+2*n*k-x = z-x+n*(2*k) by ring,show w+3*n*k-x = w-x+n*(3*k) by ring,
    Int.add_mul_emod_self_left,Int.add_mul_emod_self_left]

def test (n x y z w : ℤ) :=
  if x=y then alt n x y z w else alt n x y z w + alt n y x z w

def evaluate (n : ℤ) : Virtual →+ ℤ :=
  FreeAbelianGroup.lift fun q => test n q.1 q.2.1 q.2.2.1 q.2.2.2

private theorem evaluate_orbit (n x y z w : ℤ) :
    evaluate n (orbit x y z w) = test n x y z w := FreeAbelianGroup.lift_apply_of _ _

private theorem local_zero (n : ℤ) : locals n ≤ (evaluate n).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro p hp
  change Rel n p at hp
  apply AddMonoidHom.mem_ker.mpr
  cases hp with
  | weak x y z w =>
    rw [map_sub,evaluate_orbit,evaluate_orbit]
    by_cases h : x=y
    · subst y; exact sub_self _
    · simp [test,h,Ne.symm h,add_comm]
  | diag x y z w k =>
    rw [map_sub,evaluate_orbit,evaluate_orbit]
    simp [test,alt_diag]
  | period x y z w k =>
    rw [map_sub,evaluate_orbit,evaluate_orbit]
    simp [test,alt_period]
  | equal x y z =>
    rw [evaluate_orbit]
    simp [test,alt]
  | swap x y z w _ =>
    rw [map_add,evaluate_orbit,evaluate_orbit]
    unfold test
    rw [alt34 n x y z w,alt34 n y x z w]
    split <;> ring
  | single x w =>
    rw [evaluate_orbit]
    simp [test,alt]
  | double x z w h =>
    rw [map_add,evaluate_orbit,evaluate_orbit]
    have he : alt n z x x w = 0 := by simp [alt]
    simp [test,h,he,alt23 n x x z w]
  | triple x y z w h₁ h₂ h₃ =>
    rw [map_add,map_add,evaluate_orbit,evaluate_orbit,evaluate_orbit]
    simp only [test,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃]
    rw [alt23 n x y z w,alt23 n y x z w,alt23 n z x y w]
    ring

/-- Color triplet for g families, in the order Q, u, d. -/
def triplet (g : ℕ) : Virtual :=
  g • (orbit 2 1 2 2 - orbit 2 2 2 1 - orbit 1 1 2 3)

private theorem test_triplet {n : ℤ} (hn : 3 ≤ n) (g : ℕ) :
    evaluate n (triplet g) = -(2*(g:ℤ)) := by
  have E : test n 1 1 2 3 = 2 := by
    have hr (m : ℤ) (hm : 0 ≤ m) (hm' : m < n) : m%n=m := Int.emod_eq_of_lt hm hm'
    rw [test,ite_eq_left rfl,alt]
    rw [hr (1-1) (by omega) (by omega),hr (2-1) (by omega) (by omega),
      hr (3-1) (by omega) (by omega)]
    norm_num
  rw [triplet,map_nsmul,map_sub,map_sub,evaluate_orbit,evaluate_orbit,evaluate_orbit,E]
  simp [test,alt]
  ring

/-- T3. The color triplet alone detects the obstruction for every positive g. The favorable case
reaches every color representation. -/
theorem residual_iff {h g : ℕ} (hh : 0 < h) (hg : 0 < g) :
    (triplet g ∈ locals (ell h) ↔ h ∣ 6) ∧
    (h ∣ 6 ↔ ∀ p : Virtual, p ∈ locals (ell h)) := by
  have need (hp : triplet g ∈ locals (ell h)) : h ∣ 6 := by
    rw [← ell_cases hh]
    by_contra hn
    have ht := AddMonoidHom.mem_ker.mp (local_zero _ hp)
    rw [test_triplet (by omega)] at ht
    omega
  exact ⟨⟨need,fun hd => all_virtual hh hd _⟩,⟨all_virtual hh,fun h' => need (h' _)⟩⟩

end GHUX.Residual
