module
public import Formalizations.Dynamics.Ducci.DucciIICut
public import Formalizations.Dynamics.Ducci.DucciSixMixed
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace DucciIISmall
open DucciIIIChebotarev DucciIIIEightLayers DucciIIIEightSize DucciPrimeDensity DucciSmallDensity
open IsCyclotomicExtension Polynomial DucciIIIDensity Filter
open scoped Topology Classical

private theorem nonquartic : ¬ (2 : ZMod 17)^((17-1)/4 : ℕ) = 1 := by decide

theorem quartic (h : Splitting) (n : ℕ) [NeZero n] (h8 : 8 ∣ n) (h16 : n ∣ 16) :
    Has (cut n 4) (1 / ((n.totient:ℝ)*2)) := by
  let F := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  obtain ⟨i,hi⟩ := h8
  let z := zeta n ℚ F ^ i
  have hz : IsPrimitiveRoot z 8 := (zeta_spec n ℚ F).pow (NeZero.pos n)
    (hi.trans (Nat.mul_comm _ _))
  have hv := DucciIIIEight.trace_sq (DucciIIIEight.fourth hz)
  apply cut_density (m := 4) (k := 2) h (dvd_trans (by decide : 4 ∣ 8) ⟨i,hi⟩)
    (by decide) F hv
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
  intro b hb
  have h4 : b^4 = 2 := by rw [show 4 = 2*2 from rfl, pow_mul, hb, hv]
  have h17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hf : frob F 1 17 := (cyclotomic (E := F)
    (fun hd => (by decide : ¬ 17 ∣ 16) (hd.trans h16))).mpr h16
  have he := (fixes_two hf (by decide) (by decide : 4 ∣ 17-1) h4).mp rfl
  exact nonquartic he

theorem dyadic_tail (h : Splitting) (i : ℕ) (hi : i ≤ 3) :
    Has (fun p => r p ≤ i ∧ 16 ∣ p-1) (2^i/96) := by
  apply DucciIIIEightDistribution.accumulate h (fun p => r p ≤ i)
    (d := fun j => (1/4:ℝ)^j * (2^i/128))
  · intro j
    have hh := box_density h (show 4 ≤ j+4 by omega) (show i ≤ j+3 by omega) (by omega)
    have he : (2:ℝ)^i * 2^(j+3) * weight (j+4) = (1/4:ℝ)^j * (2^i/128) := by
      rw [weight, show j+4-1 = j+3 by omega, pow_add, pow_add, pow_add, div_pow, one_pow]
      field_simp
      ring
    rw [he] at hh
    refine hh.congr 3 fun p hp hp' => ?_
    have : Fact p.Prime := ⟨hp'⟩
    refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    have hb := DucciIIIEightSplit.bound (p := p) hp (show 4 ≤ j+4 by omega) h.2.1
    rw [exact_at hp h.2] at hb
    omega
  · have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num)).mul_right ((2:ℝ)^i/128)
    rwa [show (1-(1/4:ℝ))⁻¹ * (2^i/128) = 2^i/96 by ring] at hh

theorem two_ne {p : ℕ} [Fact p.Prime] (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  simpa using mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp)

theorem power_iff {p a : ℕ} [Fact p.Prime] (hp : 2 < p) (ha : 2^(a+1) ∣ p-1) :
    (2 : ZMod p)^((p-1)/2^(a+1)) = 1 ↔ r p + a < (p-1).factorization 2 :=
  DucciIIIEightSplit.power_test (by omega) (Nat.mul_div_cancel' ha).symm
    (ZMod.pow_card_sub_one_eq_one (two_ne hp))

theorem square_iff {p : ℕ} [Fact p.Prime] (hp : 2 < p) (h4 : 4 ∣ p-1) :
    r p < (p-1).factorization 2 ↔ 8 ∣ p-1 := by
  have hh := power_iff (a := 0) hp (dvd_trans (by decide : 2^(0+1) ∣ 4) h4)
  rw [show 2^(0+1) = 2 from rfl, show (p-1)/2 = p/2 by omega, Nat.add_zero] at hh
  rw [← hh, ← ZMod.euler_criterion p (two_ne hp), ZMod.exists_sq_eq_two_iff (by omega)]
  omega

theorem divides_iff {p k : ℕ} [Fact p.Prime] (hp : 2 < p) :
    divides (2^k) p ↔ k ≤ r p := by
  have hn := ZMod.orderOf_dvd_card_sub_one (two_ne hp)
  exact Nat.prime_two.pow_dvd_iff_le_factorization
    (ne_zero_of_dvd_ne_zero (show p-1 ≠ 0 by omega) hn)

theorem r_le {p : ℕ} [Fact p.Prime] (hp : 2 < p) : r p ≤ (p-1).factorization 2 := by
  have hd := ZMod.orderOf_dvd_card_sub_one (two_ne hp)
  have hn : p-1 ≠ 0 := by omega
  exact (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn hd) hn).mpr hd 2

theorem low_two (h : Splitting) : Has (part 3 (fun p => r p ≤ 1)) (1/16) := by
  have h8 := quartic h 8 (by decide) (by decide)
  have h16 := quartic h 16 (by decide) (by decide)
  have he := h8.diff h16 (fun p hp => ⟨dvd_trans (by decide : 8 ∣ 16) hp.1,hp.2⟩)
  rw [show (8:ℕ).totient = 4 by decide, show (16:ℕ).totient = 8 by decide] at he
  norm_num at he
  refine he.congr 3 fun p hp h' => ?_
  have : Fact p.Prime := ⟨h'⟩
  by_cases h0 : layer 3 p
  · have hh := power_iff (a := 1) hp (dvd_trans (by decide : 2^(1+1) ∣ 8) h0.1)
    rw [exact_at hp h0] at hh
    change (2 : ZMod p)^((p-1)/4) = 1 ↔ r p + 1 < 3 at hh
    have hc : ¬ 16 ∣ p-1 := h0.2
    have hb : 8 ∣ p-1 := h0.1
    simp only [part,cut,h0,hc,hb,hh,true_and,and_true,false_and,not_false_eq_true]
    omega
  · have hh : 8 ∣ p-1 → 16 ∣ p-1 := fun ht => by
      by_contra hn
      exact h0 ⟨ht,hn⟩
    simp only [part,cut,h0,and_false]
    tauto

theorem fourth (h : Splitting) : Has (divides 4) (5/12) := by
  have hl := union (low_two h) (dyadic_tail h 1 (by decide))
    (fun p hh h' => hh.2.2 h'.2)
  have he := (h.progression 4).diff hl (by
    rintro p (hp|hp)
    · exact dvd_trans (by decide : 4 ∣ 2^3) hp.2.1
    · exact dvd_trans (by decide : 4 ∣ 16) hp.2)
  rw [show (4:ℕ).totient = 2 by decide] at he
  norm_num at he
  refine he.congr 3 fun p hp h' => ?_
  have : Fact p.Prime := ⟨h'⟩
  have hd : 4 ∣ p-1 ↔ 2 ≤ (p-1).factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization (n := p-1) (k := 2) (by omega)
  have hb : 8 ∣ p-1 ↔ 3 ≤ (p-1).factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization (n := p-1) (k := 3) (by omega)
  rw [show 4 = 2^2 from rfl, divides_iff hp]
  change ((4 ∣ p-1) ∧ ¬ (r p ≤ 1 ∧ 8 ∣ p-1 ∧ ¬ 16 ∣ p-1) ∧
    (r p ≤ 1 → ¬ 16 ∣ p-1)) ↔ 2 ≤ r p
  have hr := r_le hp
  by_cases h4 : 4 ∣ p-1
  · have := square_iff hp h4
    omega
  · omega

theorem eighth (h : Splitting) : Has (divides 8) (1/12) := by
  have he := (h.progression 16).diff (dyadic_tail h 2 (by decide)) (fun _ hp => hp.2)
  rw [show (16:ℕ).totient = 8 by decide] at he
  norm_num at he
  refine he.congr 3 fun p hp h' => ?_
  have : Fact p.Prime := ⟨h'⟩
  have hd : 16 ∣ p-1 ↔ 4 ≤ (p-1).factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization (n := p-1) (k := 4) (by omega)
  have hb : 8 ∣ p-1 ↔ 3 ≤ (p-1).factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization (n := p-1) (k := 3) (by omega)
  rw [show 8 = 2^3 from rfl, divides_iff hp]
  have hr := r_le hp
  by_cases h8 : 8 ∣ p-1
  · have := (square_iff hp (by omega)).mpr h8
    omega
  · omega

theorem four_unconditional : triple 4 (7/12) (1/12) (1/3) :=
  DucciSmallDensity.four (fourth splitting_of_tauceti) (eighth splitting_of_tauceti)

theorem cubic (h : Splitting) (k d : ℕ) (hk : k+1 ≤ d) :
    Has (cut (3^d) (3^(k+1))) (1 / ((3:ℝ)^(d-1)*2*3^(k+1))) := by
  let F := CyclotomicField (3^d) ℚ
  have : IsCyclotomicExtension {3^d} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  have h3 := DucciSixMixed.cube (F := F) (n := 3^d) (dvd_pow dvd_rfl (by omega))
  have hi : Irreducible (X^(3^(k+1)) - C (2 : F)) := by
    apply irreducible_X_pow_sub_C_of_prime_pow_of_ne_two Nat.prime_three (by decide)
    intro x hx
    have hh := (h3 1 0 x (by rw [pow_one,pow_zero,mul_one,hx])).1
    omega
  have he := cut_density h (pow_dvd_pow 3 hk) (dvd_refl _) F
    (by rw [Nat.div_self (by positivity), pow_one]) hi
  rw [Nat.totient_prime_pow Nat.prime_three (by omega : 0 < d), Nat.cast_mul,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, show (3:ℕ)-1 = 2 from rfl, Nat.cast_ofNat] at he
  exact he

theorem cubic_iff {p k : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hl : 3^(k+1) ∣ p-1) (hu : ¬ 3^(k+1+1) ∣ p-1) :
    (2 : ZMod p)^((p-1)/3^(k+1)) = 1 ↔ ¬ divides 3 p := by
  have hn := two_ne hp
  have ho := ZMod.orderOf_dvd_card_sub_one hn
  rw [← orderOf_dvd_iff_pow_eq_one, divides]
  constructor
  · intro hd h3
    apply hu
    rw [pow_succ, ← Nat.dvd_div_iff_mul_dvd hl]
    exact h3.trans hd
  · intro h
    apply ((Nat.prime_three.coprime_iff_not_dvd.mpr h).symm.pow_right (k+1)).dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' hl]
    exact ho

theorem cubic_layer (h : Splitting) (k : ℕ) :
    Has (fun p => ¬ divides 3 p ∧ 3^(k+1) ∣ p-1 ∧ ¬ 3^(k+1+1) ∣ p-1)
      ((1/9:ℝ)^k * (1/9)) := by
  have hh := (cubic h k (k+1) le_rfl).diff (cubic h k (k+1+1) (by omega))
    (fun p hp => ⟨(pow_dvd_pow 3 (show k+1 ≤ k+1+1 by omega)).trans hp.1, hp.2⟩)
  have he : 1 / ((3:ℝ)^(k+1-1)*2*3^(k+1)) - 1 / (3^(k+1+1-1)*2*3^(k+1)) =
      (1/9:ℝ)^k * (1/9) := by
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ, div_pow, one_pow,
      show (9:ℝ)^k = 3^k * 3^k by rw [← mul_pow]; norm_num]
    field_simp
    ring
  rw [he] at hh
  refine hh.congr 3 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  unfold cut
  by_cases hl : 3^(k+1) ∣ p-1
  · by_cases hu : 3^(k+1+1) ∣ p-1
    · tauto
    · rw [cubic_iff hp hl hu]
      tauto
  · tauto

theorem third (h : Splitting) : Has (divides 3) (3/8) := by
  have ht : Tendsto (fun k : ℕ => (1/3:ℝ)^k * (1/2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).mul_const (1/2 : ℝ)
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/9)
    (by norm_num)).mul_right (1/9 : ℝ)
  rw [show (1-(1/9:ℝ))⁻¹ * (1/9) = 1/8 by norm_num] at hs
  have hb (j : ℕ) : Has (fun p => 3^(j+1) ∣ p-1) ((1/3:ℝ)^j * (1/2)) := by
    have hh := h.progression (3^(j+1))
    rw [Nat.totient_prime_pow Nat.prime_three (by omega), Nat.add_sub_cancel,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (3:ℕ)-1 = 2 from rfl,
      Nat.cast_ofNat] at hh
    rwa [div_pow, one_pow, div_mul_div_comm, one_mul]
  have hl := layers (fun p => ¬ divides 3 p) (fun j p => 3^(j+1) ∣ p-1)
    (fun j _ hl => (pow_dvd_pow 3 (show j+1 ≤ j+1+1 by omega)).trans hl)
    (cubic_layer h) hb ht hs
  have hd := (hb 0).diff hl (fun _ hp => hp.2)
  rw [show (1/3:ℝ)^0*(1/2)-1/8 = 3/8 by norm_num] at hd
  refine hd.congr 3 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  have hn := two_ne hp
  have hh : divides 3 p → 3^(0+1) ∣ p-1 := fun ht =>
    dvd_trans ht (ZMod.orderOf_dvd_card_sub_one hn)
  tauto

theorem three_unconditional : triple 3 (5/8) 0 (3/8) :=
  DucciSmallDensity.three (third splitting_of_tauceti)

theorem small_density : triple 3 (5/8) 0 (3/8) ∧ triple 4 (7/12) (1/12) (1/3) :=
  ⟨three_unconditional, four_unconditional⟩

end DucciIISmall
#print axioms DucciIISmall.quartic
#print axioms DucciIISmall.dyadic_tail
#print axioms DucciIISmall.four_unconditional
#print axioms DucciIISmall.cubic
#print axioms DucciIISmall.three_unconditional
#print axioms DucciIISmall.small_density
