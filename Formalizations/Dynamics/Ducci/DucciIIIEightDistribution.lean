module
public import Formalizations.Dynamics.Ducci.DucciIIIEightLayers
public import Formalizations.Dynamics.Ducci.DucciIIIEightClasses
public import Formalizations.Dynamics.Ducci.DucciIIISeven
public import Formalizations.Dynamics.Ducci.DucciSmallDensity
import Mathlib.Tactic.FieldSimp

/-!
# The length-eight distribution assuming natural densities of completely split primes


## Results and constructions

* `DucciIIIEightDistribution.series`
* `DucciIIIEightDistribution.total`
* `DucciIIIEightDistribution.accumulate`
* `DucciIIIEightDistribution.strong`
* `DucciIIIEightDistribution.medium`
* `DucciIIIEightDistribution.small`
* `DucciIIIEightDistribution.weak`
* `DucciIIIEightDistribution.absent`
* `DucciIIIEightDistribution.distribution`
* `DucciIIIEightDistribution.from_chebotarev`
-/

@[expose] public section
noncomputable section
namespace DucciIIIEightDistribution
open DucciIIIChebotarev DucciIIIEightSize DucciIIIEightLayers DucciIIIDensity
open DucciPrimeDensity DucciRadical DucciSmallDensity Filter
open scoped Topology Classical

theorem series : HasSum (fun j : ℕ => weight (j+4)) (1/896) := by
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)).mul_right
    (1/1024 : ℝ)
  rw [show (1-(1/8:ℝ))⁻¹ * (1/1024) = 1/896 by norm_num] at hh
  refine hh.congr_fun fun j => ?_
  rw [weight, show j+4-1 = j+3 by omega, pow_add, pow_add, div_pow, one_pow, div_mul_div_comm,
    one_mul, show (8:ℝ)^j = 2^j * 4^j by rw [← mul_pow]; norm_num]
  ring

theorem total : HasSum (fun j : ℕ => (1:ℝ)/2^(j+4)) (1/8) := by
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
    (1/16 : ℝ)
  rw [show (1-(1/2:ℝ))⁻¹ * (1/16) = 1/8 by norm_num] at hh
  refine hh.congr_fun fun j => ?_
  rw [pow_add, div_pow, one_pow, div_mul_div_comm]
  norm_num

theorem accumulate (h : Splitting) (P : ℕ → Prop) {d : ℕ → ℝ} {s : ℝ}
    (hd : ∀ j, Has (part (j+4) P) (d j)) (hs : HasSum d s) :
    Has (fun p => P p ∧ 16 ∣ p-1) s := by
  have ht : Tendsto (fun j : ℕ => (1/2:ℝ)^j * (1/8)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (1/8 : ℝ)
  apply layers P (fun j p => 2^(j+4) ∣ p-1)
    (fun j _ hl => (pow_dvd_pow 2 (show j+4 ≤ j+1+4 by omega)).trans hl) hd _ ht hs
  intro j
  have hh := h.progression (2^(j+4))
  rw [Nat.totient_prime_pow Nat.prime_two (by omega), Nat.mul_one, Nat.cast_pow,
    Nat.cast_ofNat, show j+4-1 = j+3 by omega, pow_add (2:ℝ) j 3] at hh
  rw [div_pow, one_pow, div_mul_div_comm, one_mul]
  rwa [show (2:ℝ)^3 = 8 by norm_num] at hh

theorem strong (h : Splitting) : Has (sizeAt 8 8) (113/448) := by
  have hc := accumulate h (sizeAt 8 8) (fun j => eight h (show 4 ≤ j+4 by omega)) (series.mul_left 2)
  have he := union (DucciIIIChebotarev.seven h) hc (by intro p hp hq; have := hq.2; omega)
  rw [show (1:ℝ)/4 + 2*(1/896) = 113/448 by norm_num] at he
  refine he.congr 17 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  rw [size_iff (by decide : 0 < 8) hp]
  by_cases hl : p % 16 = 1
  · have hm : 16 ∣ p-1 := by omega
    have hn : p%8 ≠ 7 := by omega
    tauto
  rw [DucciIIIEightClasses.outside_one (by omega) hl]
  split_ifs <;> omega

theorem medium (h : Splitting) : Has (sizeAt 8 4) (3/448) := by
  have hc := accumulate h (sizeAt 8 4) (fun j => four h (show 4 ≤ j+4 by omega)) (series.mul_left 6)
  rw [show (6:ℝ)*(1/896) = 3/448 by norm_num] at hc
  refine hc.congr 17 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  rw [size_iff (by decide : 0 < 8) hp]
  by_cases hl : p % 16 = 1
  · have hm : 16 ∣ p-1 := by omega
    tauto
  rw [DucciIIIEightClasses.outside_one (by omega) hl]
  split_ifs <;> omega

theorem small (h : Splitting) : Has (sizeAt 8 2) (3/112) := by
  have hs := (total.sub (series.mul_left 40)).div_const (3 : ℝ)
  have hc := accumulate h (sizeAt 8 2) (fun j => two h (show 4 ≤ j+4 by omega)) hs
  rw [show ((1:ℝ)/8 - 40*(1/896))/3 = 3/112 by norm_num] at hc
  refine hc.congr 17 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  rw [size_iff (by decide : 0 < 8) hp]
  by_cases hl : p % 16 = 1
  · have hm : 16 ∣ p-1 := by omega
    tauto
  rw [DucciIIIEightClasses.outside_one (by omega) hl]
  split_ifs <;> omega

theorem weak (h : Splitting) : Has (fun p => sizeAt 8 2 p ∨ sizeAt 8 4 p) (15/448) := by
  have hh := union (small h) (medium h) (by
    rintro p ⟨i,_,h2⟩ ⟨_,_,h4⟩
    exact (by decide : (2:ℕ) ≠ 4) (h2.symm.trans h4))
  rwa [show (3:ℝ)/112+3/448 = 15/448 by norm_num] at hh

theorem absent (h : Splitting) : Has (sizeAt 8 1) (5/7) := by
  have hh := (union (strong h) (weak h) (by
    rintro p ⟨i,_,h8⟩ (⟨_,_,h2⟩|⟨_,_,h4⟩)
    · exact (by decide : (8:ℕ) ≠ 2) (h8.symm.trans h2)
    · exact (by decide : (8:ℕ) ≠ 4) (h8.symm.trans h4))).compl
  rw [show (1:ℝ)-(113/448+15/448) = 5/7 by norm_num] at hh
  refine hh.congr 17 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  simp only [size_iff (by decide : 0 < 8) hp]
  have := (table (show p ≠ 2 by omega)).2.2.2
  omega

theorem distribution (h : Splitting) : triple 8 (113/448) (15/448) (5/7) := by
  refine ⟨(strong h).congr 17 ?_, (weak h).congr 17 ?_, (absent h).congr 17 ?_⟩
  all_goals
    intro p hp hp'
    have : Fact p.Prime := ⟨hp'⟩
    have hn : ¬ p ∣ 16 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    simp only [size_iff (by decide : 0 < 8) hp]
    rcases (table (show p ≠ 2 by omega)).2.2.2 with he | he | he | he <;>
      simp [classAt, DucciRadical.closure, he, hn, show NeZero p from inferInstance]

theorem from_chebotarev (h : Chebotarev) : triple 8 (113/448) (15/448) (5/7) :=
  distribution h.splitting

end DucciIIIEightDistribution
