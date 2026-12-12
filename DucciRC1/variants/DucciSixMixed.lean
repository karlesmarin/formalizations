module
public import Formalizations.Dynamics.Ducci.DucciIIIEightKummer
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace DucciSixMixed
open IsCyclotomicExtension DucciIIICyclo DucciIIIKummer
variable {F : Type*} [Field F] [CharZero F]

theorem rat_cube {i j : ℕ} {c : ℚ}
    (h : ((2 : ℚ)^i * 3^j)^2 = c^3) : 3 ∣ i ∧ 3 ∣ j := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h22 : padicValRat 2 2 = 1 := by simpa using padicValRat.self (by decide : 1 < 2)
  have h33 : padicValRat 3 3 = 1 := by simpa using padicValRat.self (by decide : 1 < 3)
  have h23 : padicValRat 2 3 = 0 := by
    simpa using (padicValRat.of_nat (p := 2) (n := 3)).trans
      (by rw [multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2:ℕ) ∣ 3), Nat.cast_zero])
  have h32 : padicValRat 3 2 = 0 := by
    simpa using (padicValRat.of_nat (p := 3) (n := 2)).trans
      (by rw [multiplicity_eq_zero_of_not_dvd (by decide : ¬ (3:ℕ) ∣ 2), Nat.cast_zero])
  have h2 := congrArg (padicValRat 2) h
  have h3 := congrArg (padicValRat 3) h
  rw [padicValRat.pow, padicValRat.pow, padicValRat.mul (by positivity) (by positivity),
    padicValRat.pow, padicValRat.pow, h22, h23] at h2
  rw [padicValRat.pow, padicValRat.pow, padicValRat.mul (by positivity) (by positivity),
    padicValRat.pow, padicValRat.pow, h32, h33] at h3
  norm_num at h2 h3
  omega

variable {n : ℕ} [NeZero n] [hF : IsCyclotomicExtension {n} ℚ F]

include hF in
theorem cube (hn : 3 ∣ n) : Independent 3 (2 : F) 3 := by
  have := IsCyclotomicExtension.isGalois {n} ℚ F
  have := IsCyclotomicExtension.finiteDimensional {n} ℚ F
  obtain ⟨κ, hk, hcomm⟩ := conjugation (F := F) (n := n)
  intro i j c h
  have hw : (2 : F)^i * 3^j ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hc : c ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 3 ≠ 0)] at h
    exact hw h
  have hf (σ : Gal(F/ℚ)) : σ (c * κ c) = c * κ c := by
    let x := σ c / c
    have hx : x^3 = 1 := by
      unfold x
      rw [div_pow, ← map_pow, ← h, map_mul, map_pow, map_pow, map_ofNat, map_ofNat,
        div_self hw]
    have hkx : κ x = x⁻¹ := by
      apply hk
      obtain ⟨k, rfl⟩ := hn
      rw [pow_mul, hx, one_pow]
    have hx0 : x ≠ 0 := div_ne_zero ((map_ne_zero σ).mpr hc) hc
    have hs : σ c = x*c := (div_mul_cancel₀ _ hc).symm
    rw [map_mul, ← hcomm σ, hs, map_mul, hkx]
    calc
      _ = (x*x⁻¹)*(c*κ c) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hx0, one_mul]
  obtain ⟨d,hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hf
  apply rat_cube (c := d)
  apply (algebraMap ℚ F).injective
  simp only [map_pow, map_mul, map_ofNat, hd]
  rw [mul_pow c (κ c), ← map_pow, ← h, map_mul, map_pow, map_pow, map_ofNat, map_ofNat, pow_two]

def traceRoot (z : F) := z + z⁻¹

omit [CharZero F] in
theorem trace12 {z : F} (hz : IsPrimitiveRoot z 12) : traceRoot z ^ 2 = 3 := by
  have h6 : z^6 = -1 := (hz.pow (a := 6) (b := 2) (by decide) rfl).eq_neg_one_of_two_right
  have hne : z^2 + 1 ≠ 0 := by
    intro he
    have hh := eq_neg_of_add_eq_zero_left he
    apply hz.pow_ne_one_of_pos_of_lt (by decide : 4 ≠ 0) (by decide)
    rw [show 4 = 2*2 by decide, pow_mul, hh, neg_one_sq]
  have h4 : z^4-z^2+1 = 0 := by
    apply (mul_eq_zero.mp (show (z^2+1)*(z^4-z^2+1) = 0 by linear_combination h6)).resolve_left hne
  have h0 := hz.ne_zero (by decide)
  unfold traceRoot
  apply mul_right_cancel₀ (pow_ne_zero 2 h0)
  rw [← mul_pow, add_mul, inv_mul_cancel₀ h0]
  linear_combination h4

include hF in
theorem roots {m : ℕ} (hm : m ∣ n) : ∃ z : F, IsPrimitiveRoot z m := by
  obtain ⟨k,hk⟩ := hm
  exact ⟨_, (zeta_spec n ℚ F).pow (NeZero.pos n) (hk.trans (Nat.mul_comm m k))⟩

omit [CharZero F] in
private theorem neg_pow {z : F} (hz : z^12 = -1) (h0 : z ≠ 0) : z^11 = -z⁻¹ := by
  apply mul_right_cancel₀ h0
  rw [neg_mul, inv_mul_cancel₀ h0, ← pow_succ]
  exact hz

omit [CharZero F] in
private theorem inv_pow12 {z : F} (hz : z^12 = 1) (h0 : z ≠ 0) : z^11 = z⁻¹ := by
  apply mul_right_cancel₀ h0
  rw [inv_mul_cancel₀ h0, ← pow_succ]
  exact hz

include hF in
theorem square (h8 : 8 ∣ n) (h12 : 12 ∣ n) (h7 : Nat.Coprime 7 n) (h11 : Nat.Coprime 11 n)
    {u v : F} (hu : u^2 = 2) (hv : v^2 = 3) : Independent 2 u v := by
  obtain ⟨κ,hk,hcomm⟩ := conjugation (F := F) (n := n)
  obtain ⟨σ,hs⟩ := power_aut (F := F) 11 h11
  obtain ⟨τ,ht⟩ := power_aut (F := F) 7 h7
  obtain ⟨x,hx⟩ := roots (F := F) h8
  obtain ⟨y,hy⟩ := roots (F := F) h12
  have hx0 := hx.ne_zero (by decide)
  have hy0 := hy.ne_zero (by decide)
  have hx4 : x^4 = -1 := (hx.pow (a := 4) (b := 2) (by decide) rfl).eq_neg_one_of_two_right
  have hy6 : y^6 = -1 := (hy.pow (a := 6) (b := 2) (by decide) rfl).eq_neg_one_of_two_right
  have hxn := (hx.pow_eq_one_iff_dvd n).mpr h8
  have hyn := (hy.pow_eq_one_iff_dvd n).mpr h12
  have hk4 (z : F) (hz : z^4 = 1) : κ z = z⁻¹ := by
    apply hk
    obtain ⟨k,h⟩ : 4 ∣ n := dvd_trans (by decide : 4 ∣ 8) h8
    rw [h, pow_mul, hz, one_pow]
  have hsx : σ x = -x⁻¹ := by
    rw [hs x hxn]
    exact neg_pow (by rw [show 12 = 8+4 by decide, pow_add, hx.pow_eq_one, one_mul, hx4]) hx0
  have hsy : σ y = y⁻¹ := by rw [hs y hyn]; exact inv_pow12 hy.pow_eq_one hy0
  have htx : τ x = x⁻¹ := by
    apply mul_right_cancel₀ hx0
    rw [ht x hxn, inv_mul_cancel₀ hx0, ← pow_succ]
    exact hx.pow_eq_one
  have hty : τ y = -y := by
    rw [ht y hyn, show 7 = 6+1 by decide, pow_succ, hy6, neg_one_mul]
  have hux : κ u = u ∧ σ u = -u ∧ τ u = u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans (DucciIIIEight.trace_sq hx4).symm) with he|he <;>
      simp only [he, map_add, map_neg, map_inv₀, hk x hxn, hsx, htx, inv_inv, inv_neg,
        neg_add, add_comm x⁻¹, add_comm (-x⁻¹), neg_neg, and_self]
  have hvy : κ v = v ∧ σ v = v ∧ τ v = -v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans (trace12 hy).symm) with he|he <;>
      simp only [he, traceRoot, map_add, map_neg, map_inv₀, hk y hyn, hsy, hty, inv_inv,
        inv_neg, neg_add, add_comm y⁻¹, add_comm (-y⁻¹), neg_neg, and_self]
  have hu0 : u ≠ 0 := by intro he; rw [he] at hu; norm_num at hu
  have hv0 : v ≠ 0 := by intro he; rw [he] at hv; norm_num at hv
  intro i j c h
  have hn := mul_ne_zero (pow_ne_zero i hu0) (pow_ne_zero j hv0)
  have hr : κ (u^i * v^j) = u^i * v^j := by rw [map_mul, map_pow, map_pow, hux.1, hvy.1]
  constructor
  · rw [← even_iff_two_dvd, ← Nat.not_odd_iff_even]
    intro hi
    refine DucciIIIEightKummer.obstruction κ σ hk4 (hcomm σ) hn hr ?_ h
    rw [map_mul, map_pow, map_pow, hux.2.1, hvy.2.1, hi.neg_pow, neg_mul]
  · rw [← even_iff_two_dvd, ← Nat.not_odd_iff_even]
    intro hj
    refine DucciIIIEightKummer.obstruction κ τ hk4 (hcomm τ) hn hr ?_ h
    rw [map_mul, map_pow, map_pow, hux.2.2, hvy.2.2, hj.neg_pow, mul_neg]

include hF in
theorem cube_sqrt (hn : 3 ∣ n) {u v : F} (hu : u^2 = 2) (hv : v^2 = 3) :
    Independent 3 u v := by
  intro i j c h
  apply cube (F := F) hn i j (c^2)
  rw [← hu, ← hv, pow_right_comm u, pow_right_comm v, ← mul_pow, h, pow_right_comm]

omit [CharZero F] in
theorem independent_mul {a b : ℕ} (hc : Nat.Coprime a b) {u v : F}
    (ha : Independent a u v) (hb : Independent b u v) : Independent (a*b) u v := by
  intro i j c h
  have h₁ := ha i j (c^b) (by rw [← pow_mul, Nat.mul_comm b a, h])
  have h₂ := hb i j (c^a) (by rw [← pow_mul, h])
  exact ⟨hc.mul_dvd_of_dvd_of_dvd h₁.1 h₂.1, hc.mul_dvd_of_dvd_of_dvd h₁.2 h₂.2⟩

variable {a b d e : ℕ}

include hF in
theorem powers (h8 : 8 ∣ n) (h12 : 12 ∣ n) (h7 : Nat.Coprime 7 n) (h11 : Nat.Coprime 11 n)
    (ha : 2^a ∣ n) (hb : 3^b ∣ n) {u v : F} (hu : u^2 = 2) (hv : v^2 = 3) :
    Independent (2^a * 3^b) u v := by
  obtain ⟨_,h₂⟩ := roots (F := F) ha
  obtain ⟨_,h₃⟩ := roots (F := F) hb
  have his := square h8 h12 h7 h11 hu hv
  have hic := cube_sqrt (dvd_trans (by decide : 3 ∣ 12) h12) hu hv
  exact independent_mul ((by decide : Nat.Coprime 2 3).pow a b) (his.pow h₂) (hic.pow h₃)

variable [hL : IsCyclotomicExtension {2^d * 3^e} ℚ F]

include hL in
theorem mixed (hd : 3 ≤ d) (he : 1 ≤ e) (ha : a ≤ d) (hb : b ≤ e)
    {u v : F} (hu : u^2 = 2) (hv : v^2 = 3) : Independent (2^a * 3^b) u v := by
  have h8 : 8 ∣ 2^d * 3^e := dvd_mul_of_dvd_left (pow_dvd_pow 2 hd) _
  have h12 : 12 ∣ 2^d * 3^e :=
    Nat.mul_dvd_mul (pow_dvd_pow 2 (show 2 ≤ d by omega)) (pow_dvd_pow 3 he)
  have hc (p : ℕ) (h₂ : p.Coprime 2) (h₃ : p.Coprime 3) : p.Coprime (2^d * 3^e) :=
    (h₂.pow_right d).mul_right (h₃.pow_right e)
  exact powers h8 h12 (hc 7 (by decide) (by decide)) (hc 11 (by decide) (by decide))
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) _) (dvd_mul_of_dvd_right (pow_dvd_pow 3 hb) _) hu hv

variable {E : Type*} [Field E] [Algebra F E]

include hL in
theorem degree (hd : 3 ≤ d) (he : 1 ≤ e) (ha : a ≤ d) (hb : b ≤ e)
    {u v : F} (hu : u^2 = 2) (hv : v^2 = 3) {x y : E}
    (hx : x^(2^a * 3^b) = algebraMap F E u) (hy : y^(2^a * 3^b) = algebraMap F E v)
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤) :
    IsGalois F E ∧ Module.finrank F E = (2^a * 3^b)^2 := by
  have hm : 2^a * 3^b ∣ 2^d * 3^e := Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 3 hb)
  obtain ⟨_, hζ⟩ := roots (F := F) hm
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu
  have hv0 : v ≠ 0 := by intro h; rw [h] at hv; norm_num at hv
  have hx0 : x ≠ 0 := by
    intro h; rw [h, zero_pow (by positivity)] at hx
    exact (map_ne_zero (algebraMap F E)).mpr hu0 hx.symm
  have hy0 : y ≠ 0 := by
    intro h; rw [h, zero_pow (by positivity)] at hy
    exact (map_ne_zero (algebraMap F E)).mpr hv0 hy.symm
  exact ⟨(finite_galois hζ hx hy hg).2, DucciIIIKummer.degree hζ hx hy hx0 hy0
    (mixed hd he ha hb hu hv) hg⟩

end DucciSixMixed

#print axioms DucciSixMixed.cube
#print axioms DucciSixMixed.square
#print axioms DucciSixMixed.mixed
#print axioms DucciSixMixed.degree
