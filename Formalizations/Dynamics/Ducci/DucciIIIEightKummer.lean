module
public import Formalizations.Dynamics.Ducci.DucciIIICyclo
public import Formalizations.Dynamics.Ducci.DucciIIIEight
public import Formalizations.Dynamics.Ducci.DucciIIILift
public import Mathlib.Algebra.Ring.Int.Parity

/-!
# Independence of two real cyclotomic traces in the dyadic tower


## Results and constructions

* `DucciIIIEightKummer.obstruction`
* `DucciIIIEightKummer.traces`
* `DucciIIIEightKummer.square`
* `DucciIIIEightKummer.sixteen`
* `DucciIIIEightKummer.power`
* `DucciIIIEightKummer.degree`
-/

@[expose] public section
noncomputable section
namespace DucciIIIEightKummer
open IsCyclotomicExtension DucciIIICyclo DucciIIIKummer

variable {F : Type*} [Field F] [CharZero F]

theorem obstruction (κ σ : F ≃ₐ[ℚ] F)
    (hinv : ∀ x : F, x^4 = 1 → κ x = x⁻¹)
    (hcomm : ∀ x : F, κ (σ x) = σ (κ x))
    {a c : F} (ha : a ≠ 0) (hreal : κ a = a) (hneg : σ a = -a)
    (hs : a = c^2) : False := by
  have hc : (κ c)^2 = c^2 := by rw [← map_pow, ← hs, hreal]
  let t := σ c / c
  have ht : t^2 = -1 := by
    unfold t
    rw [div_pow, ← map_pow, ← hs, hneg, neg_div, div_self ha]
  have hfix : κ t = t := by
    unfold t
    rw [map_div₀, hcomm]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h | h
    · rw [h]
    · rw [h, map_neg, neg_div_neg_eq]
  have ht4 : t^4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, ht, neg_one_sq]
  have ht0 : t ≠ 0 := by intro h; rw [h, zero_pow (by decide : 4 ≠ 0)] at ht4; exact zero_ne_one ht4
  have ht1 : t^2 = 1 := by
    rw [pow_two]
    exact (congrArg (fun y : F => y*t) (hfix.symm.trans (hinv t ht4))).trans (inv_mul_cancel₀ ht0)
  exact (by norm_num : (-1 : F) ≠ 1) (ht.symm.trans ht1)

theorem traces {z : F} (hz : IsPrimitiveRoot z 16) :
    let v := z^2 + (z^2)⁻¹
    let u := z + z⁻¹
    v^2 = 2 ∧ u^2 = 2 + v := by
  have h8 : z^8 = -1 := (hz.pow (a := 8) (b := 2) (by decide) rfl).eq_neg_one_of_two_right
  dsimp only
  refine ⟨DucciIIIEight.trace_sq (by rw [← pow_mul]; exact h8), ?_⟩
  rw [← inv_pow]
  linear_combination 2 * mul_inv_cancel₀ (hz.ne_zero (by decide))

omit [CharZero F] in
private theorem double (x : F) (i : ℤ) : x^(2*i) = (x^i)^2 := by
  rw [mul_comm, zpow_mul, zpow_ofNat]

variable {d : ℕ} [hF : IsCyclotomicExtension {2^d} ℚ F]

include hF in
theorem square (hd : 4 ≤ d) {z v c : F} (hz : IsPrimitiveRoot z 16) (hv : v^2 = 2)
    {i j : ℤ} (h : v^i * (z+z⁻¹)^j = c^2) : 2 ∣ i ∧ 2 ∣ j := by
  obtain ⟨κ, hk, hcomm⟩ := conjugation (F := F) (n := 2^d)
  obtain ⟨σ, hs⟩ := power_aut (F := F) (n := 2^d) 3 ((by decide : Nat.Coprime 3 2).pow_right d)
  obtain ⟨τ, ht⟩ := power_aut (F := F) (n := 2^d) 9 ((by decide : Nat.Coprime 9 2).pow_right d)
  have hinv (x : F) (hx : x^4 = 1) : κ x = x⁻¹ := by
    apply hk
    obtain ⟨k,hk⟩ : 4 ∣ 2^d := pow_dvd_pow 2 (show 2 ≤ d by omega)
    rw [hk, pow_mul, hx, one_pow]
  have hz0 := hz.ne_zero (by decide)
  have hzn : z^(2^d) = 1 := (hz.pow_eq_one_iff_dvd _).mpr (pow_dvd_pow 2 hd)
  have h8 : z^8 = -1 := (hz.pow (a := 8) (b := 2) (by decide) rfl).eq_neg_one_of_two_right
  have h9 : τ z = -z := by rw [ht z hzn, show 9 = 8+1 by decide, pow_succ, h8, neg_one_mul]
  have h6 : σ (z^2) = -(z^2)⁻¹ := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hz0)
    rw [map_pow, hs z hzn, ← pow_mul, ← pow_add, neg_mul, inv_mul_cancel₀ (pow_ne_zero 2 hz0)]
    exact h8
  let y := z^2 + (z^2)⁻¹
  have hy : y^2 = 2 := (traces hz).1
  have hky : κ y = y := by
    unfold y
    rw [map_add, map_inv₀, map_pow, hk z hzn, inv_pow, inv_inv, add_comm]
  have hsy : σ y = -y := by
    unfold y
    rw [map_add, map_inv₀, h6, inv_neg, inv_inv, neg_add, add_comm]
  have hty : τ y = y := by
    unfold y
    rw [map_add, map_inv₀, map_pow, h9, neg_sq]
  have hvv : κ v = v ∧ σ v = -v ∧ τ v = v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans hy.symm) with he | he <;>
      simp only [he, map_neg, hky, hsy, hty, and_self]
  have hv0 : v ≠ 0 := by intro he; rw [he] at hv; norm_num at hv
  have hu0 : z+z⁻¹ ≠ 0 := by
    intro he
    have h2 : z^2 = -1 := by
      have hh := congrArg (· * z) he
      rw [add_mul, inv_mul_cancel₀ hz0, ← pow_two, zero_mul] at hh
      exact eq_neg_of_add_eq_zero_left hh
    exact hz.pow_ne_one_of_pos_of_lt (by decide : 4 ≠ 0) (by decide)
      (by rw [show 4 = 2*2 by decide, pow_mul, h2, neg_one_sq])
  have hj : 2 ∣ j := by
    rw [← even_iff_two_dvd, ← Int.not_odd_iff_even]
    intro ho
    refine obstruction κ τ hinv (hcomm τ)
      (mul_ne_zero (zpow_ne_zero i hv0) (zpow_ne_zero j hu0)) ?_ ?_ h
    · rw [map_mul, map_zpow₀, map_zpow₀, hvv.1, map_add, map_inv₀, hk z hzn, inv_inv,
        add_comm z⁻¹]
    · rw [map_mul, map_zpow₀, map_zpow₀, hvv.2.2, map_add, map_inv₀, h9, inv_neg, ← neg_add,
        ho.neg_zpow, mul_neg]
  refine ⟨?_, hj⟩
  obtain ⟨l, rfl⟩ := hj
  rw [double] at h
  have hh : v^i = (c / (z+z⁻¹)^l)^2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 (zpow_ne_zero l hu0))]
    exact h
  rw [← even_iff_two_dvd, ← Int.not_odd_iff_even]
  intro ho
  exact obstruction κ σ hinv (hcomm σ) (zpow_ne_zero i hv0)
    (by rw [map_zpow₀, hvv.1]) (by rw [map_zpow₀, hvv.2.1, ho.neg_zpow]) hh

include hF in
theorem sixteen (hd : 4 ≤ d) :
    IsPrimitiveRoot (zeta (2^d) ℚ F ^ (2^(d-4) : ℕ)) 16 := by
  refine (zeta_spec (2^d) ℚ F).pow (Nat.two_pow_pos d) ?_
  rw [show 16 = (2 : ℕ)^4 by decide, ← pow_add, Nat.sub_add_cancel hd]

include hF in
theorem power (hd : 4 ≤ d) {k : ℕ} (hk : k ≤ d)
    {z v : F} (hz : IsPrimitiveRoot z 16) (hv : v^2 = 2) :
    Independent (2^k) v (z+z⁻¹) := by
  have hi : Independent 2 v (z+z⁻¹) := by
    intro i j c h
    have hm := square hd hz hv (c := c) (i := (i : ℤ)) (j := (j : ℤ))
      (by simpa only [zpow_natCast] using h)
    exact_mod_cast hm
  obtain ⟨l,hl⟩ := pow_dvd_pow 2 hk
  exact hi.pow ((zeta_spec (2^d) ℚ F).pow (Nat.two_pow_pos d) (hl.trans (Nat.mul_comm _ _)))

include hF in
theorem degree {k : ℕ} (hd : 4 ≤ d) (hk : k ≤ d)
    {z v : F} (hz : IsPrimitiveRoot z 16) (hv : v^2 = 2)
    {E : Type*} [Field E] [Algebra F E] {x y : E}
    (hx : x^(2^k) = algebraMap F E v) (hy : y^(2^k) = algebraMap F E (z+z⁻¹))
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤) :
    IsGalois F E ∧ Module.finrank F E = (2^k)^2 := by
  obtain ⟨l,hl⟩ := pow_dvd_pow 2 hk
  have hζ := (zeta_spec (2^d) ℚ F).pow (Nat.two_pow_pos d) (hl.trans (Nat.mul_comm _ _))
  have h0 : v ≠ 0 := by intro h; rw [h] at hv; norm_num at hv
  have h1 : z + z⁻¹ ≠ 0 := by
    intro h
    have hh := (traces hz).2
    have ha := (traces hz).1
    rw [h] at hh
    have he : z ^ 2 + (z ^ 2)⁻¹ = -2 := by linear_combination -hh
    rw [he] at ha
    norm_num at ha
  have xx : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hx
    exact (map_ne_zero (algebraMap F E)).mpr h0 hx.symm
  have yy : y ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hy
    exact (map_ne_zero (algebraMap F E)).mpr h1 hy.symm
  exact ⟨(finite_galois hζ hx hy hg).2, DucciIIIKummer.degree hζ hx hy xx yy (power hd hk hz hv) hg⟩

end DucciIIIEightKummer
