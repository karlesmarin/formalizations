module
public import Formalizations.Dynamics.Ducci.DucciIIIFiveSplit
public import Formalizations.Dynamics.Ducci.DucciIIIDensity
public import Formalizations.Dynamics.Ducci.DucciIIIFrobenius
public import Formalizations.Dynamics.Ducci.DucciSmallDensity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The length-five distribution assuming natural densities of completely split primes


## Results and constructions

* `DucciIIIFiveDistribution.test_exact`
* `DucciIIIFiveDistribution.layer`
* `DucciIIIFiveDistribution.series`
* `DucciIIIFiveDistribution.tail`
* `DucciIIIFiveDistribution.strong`
* `DucciIIIFiveDistribution.dichotomy`
* `DucciIIIFiveDistribution.no_weak`
* `DucciIIIFiveDistribution.distribution`
* `DucciIIIFiveDistribution.from_chebotarev`
-/

@[expose] public section
noncomputable section
namespace DucciIIIFiveDistribution

open DucciIIIChebotarev DucciIIIFive DucciIIIFiveSplit DucciIIIDensity
open DucciPrimeDensity DucciRadical DucciSmallDensity Filter
open scoped Topology Classical

variable {p k : ℕ} [Fact p.Prime]

theorem test_exact (hk : k ≠ 0) (hd : 5^k ∣ p-1) (hn : ¬ 5^(k+1) ∣ p-1) :
    test k p ↔ (B p 5).ncard = 5 := by
  have h1 := (Fact.out : p.Prime).one_lt
  have hc : 5 ∣ p-1 := (dvd_pow_self 5 hk).trans hd
  have hp : p % 5 = 1 := by omega
  obtain ⟨z,hz⟩ := exists_root hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
  have he : epsilon z ≠ 0 := by
    intro h
    have := epsilon_sq hz
    simp [h] at this
  let t := (p-1)/5^k
  have hm : p = 5^k*t+1 := by rw [show 5^k*t = p-1 from Nat.mul_div_cancel' hd]; omega
  have ht : ¬ 5 ∣ t := fun h => hn (by
    rw [pow_succ]
    exact (Nat.dvd_div_iff_mul_dvd hd).mp h)
  have aux {a : ZMod p} (ha : a ≠ 0) : a^t = 1 ↔ ¬ 5 ∣ orderOf a := by
    rw [← orderOf_dvd_iff_pow_eq_one]
    refine ⟨fun h h' => ht (h'.trans h), fun h => ?_⟩
    have ha' := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ha)
    rw [← Nat.mul_div_cancel' hd] at ha'
    exact (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h).symm.pow_right k).dvd_of_dvd_mul_left ha'
  rw [test_iff (epsilon_sq hz) hp hm, aux h2, aux he, card hp hz]
  split_ifs <;> simp_all

theorem layer (h : Splitting) (j : ℕ) :
    Has (fun p => sizeAt 5 5 p ∧ 5^(j+1) ∣ p-1 ∧ ¬ 5^(j+2) ∣ p-1)
      ((1/125:ℝ)^(j+1)) := by
  have lo := density (k := j+1) (d := j) h (by omega) le_rfl
  have hi := density (k := j+1) (d := j+1) h (by omega) (by omega)
  have hh := lo.diff hi (fun p h => ⟨(pow_dvd_pow 5 (show j+1 ≤ j+2 by omega)).trans h.1,h.2⟩)
  have he : 1 / ((((5:ℕ)^(j+1)).totient : ℝ) * ((5:ℝ)^(j+1))^2) -
      1 / ((((5:ℕ)^(j+2)).totient : ℝ) * ((5:ℝ)^(j+1))^2) = (1/125:ℝ)^(j+1) := by
    rw [Nat.totient_prime_pow (by decide) (by omega), Nat.totient_prime_pow (by decide) (by omega)]
    simp only [show j+2-1=j+1 by omega, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show (5:ℕ)-1=4 by decide, pow_succ]
    rw [show (1/125:ℝ)^j = ((5:ℝ)^j)⁻¹ ^ 3 by
      rw [inv_pow, ← pow_mul, Nat.mul_comm, pow_mul, ← inv_pow]; norm_num]
    field_simp
    ring
  rw [he] at hh
  refine hh.congr 11 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  rw [size_iff (by decide : 0 < 5) hp]
  unfold level
  by_cases hd : 5^(j+1) ∣ p-1
  · by_cases hn : 5^(j+2) ∣ p-1
    · tauto
    · rw [test_exact (by omega) hd hn]
      tauto
  · tauto

theorem series : HasSum (fun j : ℕ => (1/125:ℝ)^(j+1)) (1/124) := by
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/125) (by norm_num)).mul_right
    (1/125 : ℝ)
  rw [show (1-(1/125:ℝ))⁻¹ * (1/125) = 1/124 by norm_num] at hh
  simpa only [pow_succ] using hh

theorem tail (h : Splitting) (j : ℕ) :
    Has (fun p => 5^(j+1) ∣ p-1) ((1/5:ℝ)^j * (1/4)) := by
  have hh := h.progression (5^(j+1))
  rw [Nat.totient_prime_pow (by decide) (by omega), Nat.add_sub_cancel,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (5:ℕ)-1=4 by decide] at hh
  simpa only [one_div, inv_pow, Nat.cast_ofNat, mul_inv] using hh

theorem strong (h : Splitting) : Has (sizeAt 5 5) (47/62) := by
  have ht : Tendsto (fun j : ℕ => (1/5:ℝ)^j * (1/4)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)).mul_const (1/4 : ℝ)
  have he := layers (sizeAt 5 5) (fun j p => 5^(j+1) ∣ p-1)
    (fun j _ hd => (pow_dvd_pow 5 (show j+1 ≤ j+2 by omega)).trans hd)
    (layer h) (tail h) ht series
  have hh := union (tail h 0).compl he (fun _ hn hp => hn hp.2)
  rw [show (1:ℝ) - ((1/5)^0 * (1/4)) + 1/124 = 47/62 by norm_num] at hh
  refine hh.congr 11 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  simp only [zero_add, pow_one]
  by_cases hd : 5 ∣ p-1
  · tauto
  have h5 := DucciIIIFrobenius.five (p := p) (by omega) (by omega)
  rw [size_iff (by decide : 0 < 5) hp, h5]
  tauto

theorem dichotomy (hp : p ≠ 5) : (B p 5).ncard = 1 ∨ (B p 5).ncard = 5 := by
  by_cases hr : p % 5 = 1
  · obtain ⟨z,hz⟩ := exists_root hr
    rw [card hr hz]
    split_ifs <;> simp
  exact Or.inr (DucciIIIFrobenius.five hp hr)

theorem no_weak : Has (classAt 5 1) 0 := by
  refine DucciPrimeDensity.none.congr 11 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  rcases dichotomy (p := p) (by omega) with hb | hb <;>
    simp [classAt, DucciRadical.closure, hb]

theorem distribution (h : Splitting) : triple 5 (47/62) 0 (15/62) := by
  have g := (strong h).compl
  rw [show (1:ℝ)-47/62 = 15/62 by norm_num] at g
  refine ⟨(strong h).congr 11 ?_, no_weak, g.congr 11 ?_⟩
  all_goals
    intro p hp hp'
    have : Fact p.Prime := ⟨hp'⟩
    have hn : ¬ p ∣ 10 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    rw [size_iff (by decide : 0 < 5) hp]
    rcases dichotomy (p := p) (by omega) with hb | hb <;>
      simp [classAt, DucciRadical.closure, hb, hn, show NeZero p from inferInstance]

theorem from_chebotarev (h : Chebotarev) : triple 5 (47/62) 0 (15/62) :=
  distribution h.splitting

end DucciIIIFiveDistribution
