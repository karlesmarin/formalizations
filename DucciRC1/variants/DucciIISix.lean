module
public import Formalizations.Dynamics.Ducci.DucciIISmall
public import Formalizations.Dynamics.Ducci.DucciSixDistribution
public import Formalizations.Dynamics.Ducci.DucciSixMixedSplit
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace DucciIISix
open DucciIIIChebotarev DucciIIIEightLayers DucciIIIEightSize DucciPrimeDensity DucciIISmall
open DucciIIIDensity DucciSixDistribution DucciSixMixed Filter
open scoped Topology Classical

def s (p : ℕ) := (orderOf (3 : ZMod p)).factorization 2

theorem A2_iff (p : ℕ) : A2 p ↔ (s p = 0 ∧ r p ≤ 1) ∨ (2 ≤ s p ∧ r p ≤ s p) := by
  simp only [A2, s, r, Nat.padicValNat_def, Nat.factorization_def _ Nat.prime_two]

variable {p : ℕ} [Fact p.Prime]

theorem square_three (hp : 3 < p) :
    IsSquare (3 : ZMod p) ↔ (4 ∣ p-1 ↔ 3 ∣ p-1) := by
  have hh := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr (by omega)
  have ht : ¬ 3 ∣ p := by
    rw [Nat.dvd_prime (Fact.out : p.Prime)]
    omega
  have hs : IsSquare (p : ZMod 3) ↔ 3 ∣ p-1 := by
    rw [← ZMod.natCast_mod]
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with he|he
    · simp [he, show 3 ∣ p-1 by omega]
    · rw [he, Nat.cast_ofNat]
      simp only [show ¬ 3 ∣ p-1 by omega, iff_false]
      exact (ZMod.exists_sq_eq_two_iff (p := 3) (by decide)).not.mpr (by decide)
  by_cases h4 : 4 ∣ p-1
  · have hq := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3)
      (by omega) (by decide)
    rw [Nat.cast_ofNat, hs] at hq
    tauto
  · have hq := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3)
      (by omega) (by decide) (by omega)
    rw [Nat.cast_ofNat, hs] at hq
    tauto

theorem s_test (hp : 3 < p) :
    s p < (p-1).factorization 2 ↔ (4 ∣ p-1 ↔ 3 ∣ p-1) := by
  have hh := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hm : 2^(0+1) ∣ p-1 := by change 2 ∣ p-1; omega
  have hk := DucciIIIEightSplit.power_test (by omega : p-1 ≠ 0)
    (Nat.mul_div_cancel' hm).symm (ZMod.pow_card_sub_one_eq_one (nz_pair hp).2)
  rw [show 2^(0+1) = 2 from rfl, show (p-1)/2 = p/2 by omega, Nat.add_zero] at hk
  rw [← square_three hp, ZMod.euler_criterion p (nz_pair hp).2]
  exact hk.symm

theorem local_classes (hp : 3 < p) :
    (¬ 3 ∣ p-1 → A2 p ∧ A3 p) ∧ (3 ∣ p-1 → A2 p → 8 ∣ p-1) := by
  have ho := ZMod.orderOf_dvd_card_sub_one (nz_pair hp).2
  have hn : p-1 ≠ 0 := by omega
  have hs : s p ≤ (p-1).factorization 2 :=
    (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn ho) hn).mpr ho 2
  have hr := r_le (p := p) (by omega)
  have h4 : 4 ∣ p-1 ↔ 2 ≤ (p-1).factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hn
  have h8 : 8 ∣ p-1 ↔ 3 ≤ (p-1).factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) hn
  have h2 : 1 ≤ (p-1).factorization 2 := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp
    have := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr (by omega)
    rw [pow_one]
    omega
  have h3 := s_test hp
  simp only [A2_iff]
  constructor
  · intro hn'
    exact ⟨by omega, fun h => hn' (h.trans (ZMod.orderOf_dvd_card_sub_one (two_ne (by omega)))),
      fun h => hn' (h.trans ho)⟩
  · intro hd ha
    by_cases h4' : 4 ∣ p-1
    · have h2' := square_iff (by omega : 2 < p) h4'
      omega
    · omega

def factor (e c : ℕ) : ℝ := 1 / (2 * 3^(e-1) * 3^(2*c))

def sliceAt (k e c : ℕ) (P : ℕ → Prop) (p : ℕ) :=
  P p ∧ level3 e c p ∧ layer k p

def rect (i j p : ℕ) := r p ≤ i ∧ s p ≤ j

def stair (m p : ℕ) := (s p = 0 ∧ r p ≤ 1) ∨ (2 ≤ s p ∧ r p ≤ s p ∧ s p ≤ m+1)

variable {k e c i j m : ℕ}

theorem rectangle (h : Splitting) (hk : 3 ≤ k) (he : 1 ≤ e) (hc : c ≤ e)
    (hj : j ≤ i) (hi : i < k) :
    Has (sliceAt k e c (rect i j)) (2^i * 2^j * weight k * factor e c) := by
  let a := k-1-i
  let b := k-1-j
  have h1 : a+i = k-1 := by unfold a; omega
  have h2 : b+j = k-1 := by unfold b; omega
  have ha : a ≤ b := by omega
  have hb : b < k := by omega
  have lo := density h hk he ha hb hc
  have hi' := density h (d := k+1) (by omega) he ha (by omega) hc
  have hh := lo.diff hi' (fun p hh =>
    ⟨(pow_dvd_pow 2 (show k ≤ k+1 by omega)).trans hh.1,hh.2⟩)
  have heq : 1 / ((2:ℝ)^k * 3^(e-1) * (2^a * 2^b) * 3^(2*c)) -
      1 / (2^(k+1) * 3^(e-1) * (2^a * 2^b) * 3^(2*c)) =
      2^i * 2^j * weight k * factor e c := by
    have hc' : (4:ℝ)^(k-1) = (2^a * 2^i)*(2^b * 2^j) := by
      rw [← pow_add, ← pow_add, h1, h2, ← mul_pow]
      norm_num
    rw [weight, hc', factor, pow_succ (2:ℝ)]
    field_simp
    ring
  rw [heq] at hh
  refine hh.congr 3 fun p hp _ => ?_
  unfold sliceAt rect level3 level r s
  by_cases hl : layer k p
  · rw [exact_at hp hl]
    simp only [hl, hl.1, hl.2, false_and, not_false_eq_true, and_true, true_and]
    omega
  · have hs : 2^k ∣ p-1 → 2^(k+1) ∣ p-1 := fun hd => by
      by_contra hn
      exact hl ⟨hd,hn⟩
    tauto

theorem staircase (h : Splitting) (hk : 3 ≤ k) (he : 1 ≤ e) (hc : c ≤ e) (hm : m+1 < k) :
    Has (sliceAt k e c (stair m))
      ((2 + ∑ j ∈ Finset.range m, (2:ℝ)^(j+1) * 2^(j+2)) * weight k * factor e c) := by
  induction m with
  | zero =>
    have hh := rectangle h hk he hc (show 0 ≤ 1 by decide) (by omega)
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    rw [pow_one, pow_zero, mul_one] at hh
    refine hh.congr 0 fun p _ _ => ?_
    unfold sliceAt stair rect
    by_cases hz : level3 e c p ∧ layer k p
    · simp only [hz, and_true]
      omega
    · simp [hz]
  | succ m ih =>
    have hh := (rectangle h hk he hc (le_refl (m+2)) (by omega)).diff
      (rectangle h hk he hc (show m+1 ≤ m+2 by omega) (by omega))
      (fun p h => ⟨⟨h.1.1, by have := h.1.2; omega⟩,h.2⟩)
    have hu := union (ih (by omega)) hh (by
      intro p h₁ h₂
      apply h₂.2
      refine ⟨⟨h₂.1.1.1,?_⟩,h₁.2⟩
      have hh := h₁.1
      unfold stair at hh
      omega)
    rw [Finset.sum_range_succ]
    have heq : (2 + ∑ j ∈ Finset.range m, (2:ℝ)^(j+1) * 2^(j+2)) * weight k * factor e c +
        (2^(m+2)*2^(m+2)*weight k*factor e c - 2^(m+2)*2^(m+1)*weight k*factor e c) =
        (2 + ((∑ j ∈ Finset.range m, (2:ℝ)^(j+1)*2^(j+2)) + 2^(m+1)*2^(m+2))) *
          weight k * factor e c := by
      rw [pow_succ (2:ℝ) (m+1)]
      ring
    rw [heq] at hu
    refine hu.congr 0 fun p _ _ => ?_
    unfold sliceAt stair rect
    by_cases hz : level3 e c p ∧ layer k p
    · simp only [hz, and_true]
      omega
    · simp [hz]

theorem dyadic_slice (h : Splitting) (he : 1 ≤ e) (hc : c ≤ e) (j : ℕ) :
    Has (sliceAt (j+3) e c A2)
      ((1/2:ℝ)^(j+3) * DucciSixDensity.A2 j * factor e c) := by
  have hh := staircase h (show 3 ≤ j+3 by omega) he hc (show j+1+1 < j+3 by omega)
  have heq : (2 + ∑ l ∈ Finset.range (j+1), (2:ℝ)^(l+1) * 2^(l+2)) *
      weight (j+3) = (1/2:ℝ)^(j+3) * DucciSixDensity.A2 j := by
    rw [weight, DucciSixDensity.A2, show j+3-1 = j+2 by omega, div_pow, one_pow]
    field_simp
  rw [heq] at hh
  refine hh.congr 4 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  unfold sliceAt stair
  rw [A2_iff]
  by_cases hz : level3 e c p ∧ layer (j+3) p
  · have h3 : 3 ∣ p-1 := (dvd_pow dvd_rfl (by omega : e ≠ 0)).trans hz.1.1
    have h4 : 4 ∣ p-1 := (pow_dvd_pow 2 (show 2 ≤ j+3 by omega)).trans hz.2.1
    have hs := (s_test hp).mpr (iff_of_true h4 h3)
    rw [exact_at (by omega) hz.2] at hs
    simp only [hz, and_true]
    omega
  · simp [hz]

def filtered (e c p : ℕ) := A2 p ∧ 8 ∣ p-1 ∧ level3 e c p

theorem filtered_has (h : Splitting) (he : 1 ≤ e) (hc : c ≤ e) :
    Has (filtered e c) (alpha * factor e c) := by
  have ht : Tendsto (fun j : ℕ => (1/2:ℝ)^j * (1/4)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (1/4 : ℝ)
  have hb (j : ℕ) : Has (fun p => 2^(j+3) ∣ p-1) ((1/2:ℝ)^j * (1/4)) := by
    have hh := h.progression (2^(j+3))
    rw [Nat.totient_prime_pow Nat.prime_two (by omega), Nat.mul_one, Nat.cast_pow,
      Nat.cast_ofNat, show j+3-1 = j+2 by omega, pow_add (2:ℝ) j 2] at hh
    rw [div_pow, one_pow, div_mul_div_comm, one_mul]
    rwa [show (2:ℝ)^2 = 4 by norm_num] at hh
  have hd (j : ℕ) := (dyadic_slice h he hc j).congr
    (Q := fun p => (A2 p ∧ level3 e c p) ∧ 2^(j+3) ∣ p-1 ∧ ¬ 2^(j+1+3) ∣ p-1)
    0 (by intro p _ _; unfold sliceAt layer; rw [show j+1+3 = j+3+1 by omega]; tauto)
  rw [show alpha = 9/56 from DucciSixDensity.series.1]
  have hl := layers (fun p => A2 p ∧ level3 e c p) (fun j p => 2^(j+3) ∣ p-1)
    (fun j _ hl => (pow_dvd_pow 2 (show j+3 ≤ j+1+3 by omega)).trans hl)
    hd hb ht (DucciSixDensity.sum_A2.mul_right (factor e c))
  refine hl.congr 0 fun p _ _ => ?_
  unfold filtered
  rw [show 2^(0+3) = 8 from rfl]
  tauto

theorem domain_zero (hp : 3 < p) : level3 1 0 p ↔ 3 ∣ p-1 := by
  have hn : p-1 ≠ 0 := by omega
  have h2 := ZMod.orderOf_dvd_card_sub_one (two_ne (by omega : 2 < p))
  have h3 := ZMod.orderOf_dvd_card_sub_one (nz_pair hp).2
  unfold level3
  rw [pow_one, Nat.add_zero, Nat.add_zero]
  exact ⟨fun h => h.1, fun h => ⟨h,
    (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn h2) hn).mpr h2 3,
    (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn h3) hn).mpr h3 3⟩⟩

theorem other (h : Splitting) : Has (fun p => ¬ 3 ∣ p-1) (1/2) := by
  have hh := (h.progression 3).compl
  rw [show (3:ℕ).totient = 2 by decide] at hh
  norm_num at hh
  exact hh

theorem dyadic_of (h : Splitting) : Has A2 ((1+alpha)/2) := by
  have hu := union (other h) (filtered_has h (show 1 ≤ 1 by decide) (Nat.zero_le _)) (by
    intro p h₁ h₂
    exact h₁ h₂.2.2.1)
  rw [show 1/2 + alpha * factor 1 0 = (1+alpha)/2 by norm_num [factor]; ring] at hu
  refine hu.congr 4 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  have hh := local_classes hp
  unfold filtered
  rw [domain_zero hp]
  by_cases h3 : 3 ∣ p-1
  · exact ⟨fun h => h.elim (fun h => False.elim (h h3)) And.left,
      fun h => Or.inr ⟨h,hh.2 h3 h,h3⟩⟩
  · exact iff_of_true (Or.inl h3) (hh.1 h3).1

theorem domain_exact (hp : 3 < p) (hl : 3^e ∣ p-1) (hu : ¬ 3^(e+1) ∣ p-1) :
    level3 e e p ↔ A3 p := by
  have hn : p-1 ≠ 0 := by omega
  have h2 := ZMod.orderOf_dvd_card_sub_one (two_ne (by omega : 2 < p))
  have h3 := ZMod.orderOf_dvd_card_sub_one (nz_pair hp).2
  have he : (p-1).factorization 3 = e := by
    rw [Nat.prime_three.pow_dvd_iff_le_factorization hn] at hl hu
    omega
  have ht (x : ℕ) (hx : x ∣ p-1) : 3 ∣ x ↔ 1 ≤ x.factorization 3 :=
    Nat.prime_three.pow_dvd_iff_le_factorization (k := 1) (ne_zero_of_dvd_ne_zero hn hx)
  unfold level3 A3
  rw [ht _ h2, ht _ h3, he, and_iff_right hl]
  omega

/-- The extra event has the same relative density on every ternary cut. -/
def Cuts (P : ℕ → Prop) (u : ℝ) :=
  ∀ {e c : ℕ}, 1 ≤ e → c ≤ e → Has (fun p => P p ∧ level3 e c p) (u * factor e c)

theorem cuts_dyadic (h : Splitting) : Cuts A2 alpha := by
  intro e c he hc
  refine (filtered_has h he hc).congr 4 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  refine ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,?_,h.2⟩⟩
  exact (local_classes hp).2 ((dvd_pow dvd_rfl (by omega : e ≠ 0)).trans h.2.1) h.1

theorem cuts_all (h : Splitting) : Cuts (fun _ => True) 1 := by
  intro e c he hc
  rw [one_mul]
  exact (density3 h he hc).congr 0 (by intros; simp)

variable {P : ℕ → Prop} {u : ℝ}

theorem joint_slice (hc : Cuts P u) (k : ℕ) :
    Has (fun p => (P p ∧ A3 p) ∧ 3^(k+1) ∣ p-1 ∧ ¬ 3^(k+1+1) ∣ p-1)
      ((2 / 3 ^ (k + 1) : ℝ) * (1 / 3) ^ (2 * (k + 1)) * (u/2)) := by
  have hh := (hc (show 1 ≤ k+1 by omega) le_rfl).diff
    (hc (show 1 ≤ k+1+1 by omega) (show k+1 ≤ k+1+1 by omega))
    (fun p h => ⟨h.1,(pow_dvd_pow 3 (show k+1 ≤ k+1+1 by omega)).trans h.2.1,
      h.2.2⟩)
  have he : u * factor (k+1) (k+1) - u * factor (k+1+1) (k+1) =
      (2 / 3 ^ (k + 1) : ℝ) * (1 / 3) ^ (2 * (k+1)) * (u/2) := by
    rw [factor, factor, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ (3:ℝ) k,
      div_pow, one_pow]
    field_simp
    ring
  rw [he] at hh
  refine hh.congr 4 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  have he' : ((P p ∧ level3 (k+1) (k+1) p) ∧ ¬ (P p ∧ level3 (k+1+1) (k+1) p)) ↔
      (P p ∧ level3 (k+1) (k+1) p) ∧ ¬ 3^(k+1+1) ∣ p-1 := by
    unfold level3
    tauto
  rw [he']
  constructor
  · rintro ⟨⟨ha,hd⟩,hu⟩
    exact ⟨⟨ha,(domain_exact hp hd.1 hu).mp hd⟩,hd.1,hu⟩
  · rintro ⟨⟨ha,hb⟩,hl,hu⟩
    exact ⟨⟨ha,(domain_exact hp hl hu).mpr hb⟩,hu⟩

theorem joint_of (h : Splitting) (hc : Cuts P u)
    (ho : ∀ p ≥ 4, Nat.Prime p → ¬ 3 ∣ p-1 → P p) :
    Has (fun p => P p ∧ A3 p) ((1+u*beta)/2) := by
  have ht : Tendsto (fun k : ℕ => (1/3:ℝ)^k * (1/2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).mul_const (1/2 : ℝ)
  have hb (j : ℕ) : Has (fun p => 3^(j+1) ∣ p-1) ((1/3:ℝ)^j * (1/2)) := by
    have hh := h.progression (3^(j+1))
    rw [Nat.totient_prime_pow Nat.prime_three (by omega), Nat.add_sub_cancel,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (3:ℕ)-1 = 2 from rfl,
      Nat.cast_ofNat] at hh
    rwa [div_pow, one_pow, div_mul_div_comm, one_mul]
  have hl := layers (fun p => P p ∧ A3 p) (fun j p => 3^(j+1) ∣ p-1)
    (fun j _ hl => (pow_dvd_pow 3 (show j+1 ≤ j+1+1 by omega)).trans hl)
    (joint_slice hc) hb ht (DucciSixDensity.sum_A3.mul_right (u/2))
  have hh := union (other h) hl (fun p h₁ h₂ => h₁ h₂.2)
  rw [show beta = 1/13 from DucciSixDensity.series.2]
  rw [show (1:ℝ)/2 + 1/13 * (u/2) = (1+u*(1/13))/2 by ring] at hh
  refine hh.congr 4 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  by_cases h3 : 3 ∣ p-1
  · exact ⟨fun h => h.elim (fun h => False.elim (h h3)) And.left,
      fun h => Or.inr ⟨h,h3⟩⟩
  · exact iff_of_true (Or.inl h3) ⟨ho p hp hp' h3,((local_classes hp).1 h3).2⟩

theorem dyadic : Has A2 ((1+alpha)/2) := dyadic_of splitting_of_tauceti

theorem ternary : Has A3 ((1+beta)/2) := by
  have hh := joint_of splitting_of_tauceti (cuts_all splitting_of_tauceti)
    (fun _ _ _ _ => trivial)
  simpa only [one_mul, true_and] using hh

theorem joint : Has (fun p => A2 p ∧ A3 p) ((1+alpha*beta)/2) := by
  refine joint_of splitting_of_tauceti (cuts_dyadic splitting_of_tauceti) ?_
  intro p hp hp' h3
  have : Fact p.Prime := ⟨hp'⟩
  exact ((local_classes hp).1 h3).1

open DucciJointDensity in
theorem six_density :
    Has (exactSize 1) (141/364) ∧ Has (exactSize 2) (27/364) ∧
    Has (exactSize 3) (47/1456) ∧ Has (exactSize 6) (737/1456) :=
  DucciSixDistribution.distribution dyadic ternary joint

end DucciIISix
#print axioms DucciIISix.local_classes
#print axioms DucciIISix.dyadic
#print axioms DucciIISix.ternary
#print axioms DucciIISix.joint
#print axioms DucciIISix.six_density
