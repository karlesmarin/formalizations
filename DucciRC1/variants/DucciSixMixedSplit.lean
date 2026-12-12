module
public import Formalizations.Dynamics.Ducci.DucciSixMixedTower
public import Formalizations.Dynamics.Ducci.DucciIIIFiveSplit
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace DucciSixMixed

open DucciIIIChebotarev DucciPrimeDensity NumberField IsCyclotomicExtension IntermediateField
attribute [local instance] Ideal.Quotient.field

variable {p n m l a b c d e : ℕ}

def cut (n m l p : ℕ) :=
  n ∣ p-1 ∧ (2 : ZMod p)^((p-1)/m) = 1 ∧ (3 : ZMod p)^((p-1)/l) = 1

def level (d e a b c p : ℕ) :=
  2^d ∣ p-1 ∧ 3^e ∣ p-1 ∧
  (orderOf (2 : ZMod p)).factorization 2 + a < (p-1).factorization 2 ∧
  (orderOf (3 : ZMod p)).factorization 2 + b < (p-1).factorization 2 ∧
  (orderOf (2 : ZMod p)).factorization 3 + c ≤ (p-1).factorization 3 ∧
  (orderOf (3 : ZMod p)).factorization 3 + c ≤ (p-1).factorization 3

def level3 (e c p : ℕ) :=
  3^e ∣ p-1 ∧
  (orderOf (2 : ZMod p)).factorization 3 + c ≤ (p-1).factorization 3 ∧
  (orderOf (3 : ZMod p)).factorization 3 + c ≤ (p-1).factorization 3

theorem fixes_nat {E : Type} [Field E] [NumberField E] {σ : Gal(E/ℚ)}
    [Fact p.Prime] (hf : frob E σ p) (ha : 0 < a) (hp : a < p)
    (hm : m ∣ p-1) {x : E} (hx : x^m = a) :
    σ x = x ↔ (a : ZMod p)^((p-1)/m) = 1 := by
  obtain ⟨Q,hQ,hc,h⟩ := hf
  have hm0 := ne_zero_of_dvd_ne_zero (show p-1 ≠ 0 by omega) hm
  have he : p = m*((p-1)/m)+1 := by rw [Nat.mul_div_cancel' hm]; omega
  let X : 𝓞 E := ⟨x, IsIntegral.of_pow (Nat.pos_of_ne_zero hm0)
    (by rw [hx]; exact isIntegral_natCast a)⟩
  have hX : X^m = a := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_natCast]
    exact hx)
  have hn : Ideal.Quotient.mk Q (a : 𝓞 E) ≠ 0 := by
    rw [map_natCast]
    exact mt (CharP.cast_eq_zero_iff (𝓞 E ⧸ Q) p a).mp (Nat.not_dvd_of_pos_of_lt ha hp)
  have heq := DucciIIIFiveSplit.radical_iff h he hm0 hX (map_natCast _ a) hn
  rw [RingOfIntegers.ext_iff, map_natCast] at heq
  let f := ZMod.castHom (dvd_refl p) (𝓞 E ⧸ Q)
  refine heq.trans ?_
  rw [← f.injective.eq_iff (a := (a : ZMod p)^((p-1)/m)), map_pow, map_natCast, map_one]

theorem cut_density [NeZero n] (h : Splitting) (hm : m ∣ n) (hl : l ∣ n)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsCyclotomicExtension {n} ℚ F] [IsGalois ℚ E] {x y : E}
    (hx : x^m = 2) (hy : y^l = 3) (hg : adjoin F ({x,y} : Set E) = ⊤)
    {k : ℕ} (hk : Module.finrank ℚ E = k) : Has (cut n m l) (1 / (k:ℝ)) := by
  have hd := h E
  rw [hk] at hd
  refine hd.congr (n+4) fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  have hp0 : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt (NeZero.pos n) (by omega)
  have aux {σ : Gal(E/ℚ)} (hf : frob E σ p) (hh : n ∣ p-1) :
      σ x = x ∧ σ y = y ↔
      (2 : ZMod p)^((p-1)/m) = 1 ∧ (3 : ZMod p)^((p-1)/l) = 1 := by
    have h2 := fixes_nat hf (by decide : 0 < 2) (by omega) (hm.trans hh) (x := x)
      (by simpa using hx)
    have h3 := fixes_nat hf (by decide : 0 < 3) (by omega) (hl.trans hh) (x := y)
      (by simpa using hy)
    simpa using and_congr h2 h3
  constructor
  · intro hf
    have hh := (fixes_base hf hp0 F).mp (fun _ => rfl)
    exact ⟨hh,(aux hf hh).mp ⟨rfl,rfl⟩⟩
  · rintro ⟨hh,ht⟩
    obtain ⟨σ,hf⟩ := exists_frob E (p := p)
    obtain ⟨h1,h2⟩ := (aux hf hh).mpr ht
    let s : DucciIIIGaloisFiber.Fiber E (1 : Gal(F/ℚ)) := ⟨σ,(fixes_base hf hp0 F).mpr hh⟩
    let w : DucciIIIGaloisFiber.Fiber E (1 : Gal(F/ℚ)) := ⟨1,fun _ => rfl⟩
    have heq : σ = 1 := congrArg Subtype.val
      (DucciIIIGaloisFiber.ext hg (s := s) (t := w) h1 h2)
    rwa [← heq]

theorem power_test {z : ZMod p} [Fact p.Prime] (hz : z ≠ 0) (hm : 2^a * 3^c ∣ p-1) :
    z^((p-1)/(2^a * 3^c)) = 1 ↔
      (orderOf z).factorization 2 + a ≤ (p-1).factorization 2 ∧
      (orderOf z).factorization 3 + c ≤ (p-1).factorization 3 := by
  have hn := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hz)
  have h0 := ne_zero_of_dvd_ne_zero hn hd
  rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_div_iff_mul_dvd hm,
    ← Nat.factorization_le_iff_dvd (mul_ne_zero (by positivity) h0) hn,
    Nat.factorization_mul (by positivity) h0, Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  constructor
  · intro h
    have h2 := h 2
    have h3 := h 3
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (2:ℕ) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (3:ℕ) ≠ 2)] at h2 h3
    omega
  · rintro ⟨h2,h3⟩ l
    by_cases h : l = 2
    · simp [h]
      omega
    by_cases h' : l = 3
    · simp [h']
      omega
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h',
      zero_add]
    exact (Nat.factorization_le_iff_dvd h0 hn).mpr hd l

theorem nz_pair [Fact p.Prime] (hp : 3 < p) : (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
  have aux (k : ℕ) (h0 : 0 < k) (h : k < p) : (k : ZMod p) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff (ZMod p) p k).mp (Nat.not_dvd_of_pos_of_lt h0 h)
  simpa using And.intro (aux 2 (by decide) (by omega)) (aux 3 (by decide) hp)

theorem cut_iff [Fact p.Prime] (hp : 3 < p) (ha : a ≤ b) (hb : b < d) (hc : c ≤ e) :
    cut (2^d * 3^e) (2^(a+1)*3^c) (2^(b+1)*3^c) p ↔ level d e a b c p := by
  obtain ⟨h2,h3⟩ := nz_pair hp
  have heq : 2^d * 3^e ∣ p-1 ↔ 2^d ∣ p-1 ∧ 3^e ∣ p-1 :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun h => ((by decide : Nat.Coprime 2 3).pow d e).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  unfold cut level
  rw [← and_assoc (a := 2^d ∣ p-1), ← heq]
  refine and_congr_right fun h => ?_
  have h1 := (Nat.mul_dvd_mul (pow_dvd_pow 2 (show a+1 ≤ d by omega))
    (pow_dvd_pow 3 hc)).trans h
  have h2' := (Nat.mul_dvd_mul (pow_dvd_pow 2 hb) (pow_dvd_pow 3 hc)).trans h
  rw [power_test h2 h1, power_test h3 h2']
  omega

theorem density (h : Splitting) (hd : 3 ≤ d) (he : 1 ≤ e) (ha : a ≤ b) (hb : b < d)
    (hc : c ≤ e) :
    Has (level d e a b c) (1 / ((2:ℝ)^d * 3^(e-1) * (2^a * 2^b) * 3^(2*c))) := by
  apply with_distinct a b c d e hd he
  intro F E _ _ _ _ _ _ u v x y hu hv hx hy hg
  obtain ⟨hgal,_,_,hdeg⟩ := distinct hd he ha hb hc hu hv hx hy hg
  have hx' : x^(2^(a+1)*3^c) = 2 := by
    rw [pow_succ, mul_right_comm, pow_mul, hx, ← map_pow, hu, map_ofNat]
  have hy' : y^(2^(b+1)*3^c) = 3 := by
    rw [pow_succ, mul_right_comm, pow_mul, hy, ← map_pow, hv, map_ofNat]
  have h1 := Nat.mul_dvd_mul (pow_dvd_pow 2 (show a+1 ≤ d by omega)) (pow_dvd_pow 3 hc)
  have h2 := Nat.mul_dvd_mul (pow_dvd_pow 2 hb) (pow_dvd_pow 3 hc)
  have H := cut_density h h1 h2 hx' hy' hg hdeg
  rw [Nat.totient_mul ((by decide : Nat.Coprime 2 3).pow d e),
    Nat.totient_prime_pow Nat.prime_two (show 0 < d by omega),
    Nat.totient_prime_pow Nat.prime_three he, show 2-1 = 1 from rfl, show 3-1 = 2 from rfl,
    mul_one] at H
  have hpow : (2:ℝ)^d = 2^(d-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at H
  rw [hpow, Nat.mul_comm 2 c, pow_mul]
  convert H.congr 4 (Q := level d e a b c) (fun p hp hp' => by
    have : Fact p.Prime := ⟨hp'⟩
    exact cut_iff (by omega) ha hb hc) using 1
  ring

theorem power3_test {z : ZMod p} [Fact p.Prime] (hz : z ≠ 0) (hm : 3^c ∣ p-1) :
    z^((p-1)/3^c) = 1 ↔ (orderOf z).factorization 3 + c ≤ (p-1).factorization 3 := by
  have hn := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hz)
  have h2 := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn hd) hn).mpr hd 2
  simpa only [pow_zero, one_mul, add_zero, and_iff_right h2] using
    power_test hz (a := 0) (c := c) (by simpa using hm)

theorem density3 (h : Splitting) (he : 1 ≤ e) (hc : c ≤ e) :
    Has (level3 e c) (1 / ((2:ℝ) * 3^(e-1) * 3^(2*c))) := by
  let F := CyclotomicField (3^e) ℚ
  have : IsCyclotomicExtension {3^e} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  apply with_pair F 2 3 (3^c) (3^c) (by positivity) (by positivity)
  intro E _ _ _ x y hx hy hg
  have hm := pow_dvd_pow 3 hc
  obtain ⟨_,hζ⟩ := roots (F := F) hm
  have hi := (cube (F := F) (show 3 ∣ 3^e from dvd_pow_self 3 (by omega))).pow hζ
  obtain ⟨_,hr⟩ := DucciIIIKummer.degree_dvd (dvd_refl _) hζ hx hy (by norm_num)
    (by norm_num) hi hg
  rw [map_ofNat] at hx hy
  have := normal_radicals hm hx hy hg
  have : IsGalois ℚ E := IsGalois.mk
  have hdeg := (Module.finrank_mul_finrank ℚ F E).symm
  rw [hr, IsCyclotomicExtension.finrank F
    (Polynomial.cyclotomic.irreducible_rat (by positivity : 0 < 3^e))] at hdeg
  have H := cut_density h hm hm hx hy hg hdeg
  rw [Nat.totient_prime_pow Nat.prime_three he, show 3-1 = 2 from rfl] at H
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at H
  rw [Nat.mul_comm 2 c, pow_mul, sq, mul_comm (2:ℝ)]
  refine H.congr 4 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨h2,h3⟩ := nz_pair (by omega : 3 < p)
  exact and_congr_right (fun hk => and_congr (power3_test h2 (hm.trans hk))
    (power3_test h3 (hm.trans hk)))

end DucciSixMixed

#print axioms DucciSixMixed.cut_density
#print axioms DucciSixMixed.density
#print axioms DucciSixMixed.density3
