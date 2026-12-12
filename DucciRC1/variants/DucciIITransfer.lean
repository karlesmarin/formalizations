module
public import Formalizations.Dynamics.Ducci.DucciIIITauCeti
public import Formalizations.Dynamics.Ducci.DucciIIRadicalField
public import Formalizations.Dynamics.Ducci.DucciFrobTest
public import Formalizations.Dynamics.Ducci.DucciTailCover
public import Formalizations.Dynamics.Ducci.DucciIIClasses
public import Formalizations.Dynamics.Ducci.DucciIIGcd

@[expose] public section
noncomputable section
namespace DucciIIGeneral
open DucciIIIChebotarev DucciIIIResidual DucciTailCover
open NumberField DucciPrimeDensity DucciRadical
attribute [local instance] Ideal.Quotient.field
open scoped Classical

variable {S : Type} [CommRing S] [IsDomain S] {Q : Ideal S} [Q.IsMaximal]
    {p n m j a t : ℕ} [Fact p.Prime] [NeZero n] [CharP (S ⧸ Q) p]

omit [Q.IsMaximal] [NeZero n] in
theorem iterates (φ : S →ₐ[ℤ] S) (h : φ.IsArithFrobAt Q) (hp : Nat.Coprime p n)
    {z y : S} (hz : z^n = 1) (hy : y^m = 1+z^j) :
    (φ^[n.totient] y)^m = y^m := by
  have hn : (n : S) ∉ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff _ p]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp hp
  have hf := h.apply_of_pow_eq_one hz hn
  rw [card_integer (p := p)] at hf
  have aux (i : ℕ) : (φ^[i] y)^m = 1 + (z^j)^(p^i) := by
    induction i with
    | zero => simp [hy]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← map_pow, ih, map_add, map_one, map_pow,
        map_pow, hf, pow_right_comm z p j, ← pow_mul, pow_succ']
  rw [aux, pow_eq_pow_of_modEq (Nat.ModEq.pow_totient hp)
    (show (z^j)^n = 1 by rw [pow_right_comm, hz, one_pow]), pow_one, hy]

omit [Fact p.Prime] [CharP (S ⧸ Q) p] in
theorem lift_ratio {L : Type*} [Field L] (ρ : S →+* L)
    (hn : ((2*n : ℕ) : L) ≠ 0) (hm : ((m*n : ℕ) : L) ≠ 0)
    (hm0 : 0 < m) (ha : 0 < a) {z u v : S} (hz : z^n = 1)
    (hv : v^m = 1+z^j) (hu : u^m = v^m) :
    (1+ρ z^j ≠ 0 → (ρ u / ρ v)^a = (ρ z^j)^t) ↔ u^a = (z^j)^t * v^a := by
  have hzj : (z^j)^n = 1 := by rw [pow_right_comm, hz, one_pow]
  by_cases hv0 : ρ v = 0
  · have hn0 : 1 + ρ z^j = 0 := by
      rw [← map_pow, ← map_one ρ, ← map_add, ← hv, map_pow, hv0, zero_pow hm0.ne']
    have hminus : z^j = -1 := by
      apply same_root ρ hn (by simp)
      · rw [mul_comm, pow_mul, hzj, one_pow, mul_comm, pow_mul, neg_sq, one_pow, one_pow]
      · rw [map_pow, map_neg, map_one]
        exact eq_neg_of_add_eq_zero_right hn0
    have hvz : v = 0 := by
      apply eq_zero_of_pow_eq_zero (n := m)
      rw [hv,hminus,add_neg_cancel]
    have huz : u = 0 := by
      apply eq_zero_of_pow_eq_zero (n := m)
      rw [hu,hvz,zero_pow hm0.ne']
    rw [hvz,huz,zero_pow ha.ne',mul_zero]
    simp [hn0]
  have hv1 : 1+ρ z^j ≠ 0 := by
    rw [← map_pow, ← map_one ρ, ← map_add, ← hv, map_pow]
    exact pow_ne_zero m hv0
  rw [imp_iff_right hv1, div_pow, div_eq_iff (pow_ne_zero _ hv0)]
  constructor
  · intro he
    have hn' : ρ (z^j) ≠ 0 := by
      intro h0
      have hh := congrArg ρ hzj
      rw [map_pow,h0,zero_pow (NeZero.ne n),map_one] at hh
      exact zero_ne_one hh
    apply same_root ρ hm
    · rw [map_mul, map_pow ρ (z^j), map_pow ρ v]
      exact mul_ne_zero (pow_ne_zero _ hn') (pow_ne_zero _ hv0)
    · rw [mul_pow, pow_right_comm u a, pow_right_comm v a, pow_mul u, hu,
        pow_right_comm (z^j) t, mul_comm m n, pow_mul (z^j), hzj, one_pow, one_pow, one_mul]
      rw [pow_mul v, pow_right_comm v m n]
    · simpa only [map_mul, map_pow] using he
  · intro he
    simpa only [map_mul, map_pow] using congrArg ρ he

theorem common_residue {E : Type} [Field E] [NumberField E] {σ : Gal(E/ℚ)}
    {p q n : ℕ} [NeZero n] {z : 𝓞 E} (hz : IsPrimitiveRoot z n) (hp : ¬ p ∣ n)
    (hq : ¬ q ∣ n) (hf : frob E σ p) (hg : frob E σ q) : Nat.ModEq n p q := by
  have hw := hz.map_of_injective (f := algebraMap (𝓞 E) E) RingOfIntegers.coe_injective
  apply hw.pow_inj (Nat.mod_lt p (NeZero.pos n)) (Nat.mod_lt q (NeZero.pos n))
  rw [hw.eq_orderOf, pow_mod_orderOf, pow_mod_orderOf, ← on_root hf hp hw.pow_eq_one,
    ← on_root hg hq hw.pow_eq_one]

theorem lift_criterion {E : Type} [Field E] [NumberField E] {σ : Gal(E/ℚ)}
    (hf : frob E σ p) (hpn : Nat.Coprime p n) (hp2 : 2 < p)
    (hpm : ¬ p ∣ m) (hm0 : 0 < m) (hc : Nat.Coprime t n) (ht : 0 < t)
    (he : p^n.totient = m*t+1) {z : 𝓞 E} (hz : IsPrimitiveRoot z n)
    (x : ℕ → 𝓞 E) (hx : ∀ j, (x j)^m = 1+z^j) (b : Fin n) :
    b ∈ B p n ↔ ∃ a : ℕ, 0 < a ∧ ∀ j < n,
      ((MulSemiringAction.toAlgHom ℤ (𝓞 E) σ)^[n.totient] (x j))^a =
        (z^j)^(t*b.val)*(x j)^a := by
  obtain ⟨Q,hQ,hC,h⟩ := hf
  have hp := (Fact.out : p.Prime)
  have hnp := hp.coprime_iff_not_dvd.mp hpn
  have h2p := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp2
  have hn : ((2*n : ℕ) : (𝓞 E) ⧸ Q) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p, hp.dvd_mul]
    exact not_or.mpr ⟨h2p,hnp⟩
  have hm : ((m*n : ℕ) : (𝓞 E) ⧸ Q) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p, hp.dvd_mul]
    exact not_or.mpr ⟨hpm,hnp⟩
  have hf' : Nat.card (ℤ ⧸ Q.under ℤ)^n.totient = m*t+1 := by
    rw [card_integer (p := p), he]
  rw [DucciFrobTest.criterion h hpn ht hc hf' (primitive_mod (Q := Q) hnp hz)
    x (fun j _ => hx j) hm0 b]
  apply exists_congr
  intro a
  refine and_congr_right fun ha => ?_
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  exact lift_ratio (Ideal.Quotient.mk Q) hn hm hm0 ha hz.pow_eq_one (hx j)
    (iterates _ h hpn hz.pow_eq_one (hx j))

theorem cut_part {E : Type} [Field E] [NumberField E] {σ : Gal(E/ℚ)}
    (hf : frob E σ p) (hpn : Nat.Coprime p n) (hp2 : 2 < p)
    (hpm : ¬ p ∣ m) (hm0 : 0 < m) (hd : m ∣ p^n.totient - 1)
    (hc : Nat.Coprime ((p^n.totient-1)/m) n)
    {z : 𝓞 E} (hz : IsPrimitiveRoot z n) (x : ℕ → 𝓞 E)
    (hx : ∀ j, (x j)^m = 1+z^j) (b : Fin n) :
    b ∈ B p n ↔ ∃ a : ℕ, 0 < a ∧ ∀ j < n,
      ((MulSemiringAction.toAlgHom ℤ (𝓞 E) σ)^[n.totient] (x j))^a =
        (z^j)^(((p^n.totient-1)/m)*b.val)*(x j)^a := by
  have hh : 1 < p^n.totient :=
    one_lt_pow₀ (by omega : 1 < p) (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  apply lift_criterion hf hpn hp2 hpm hm0 hc _ _ hz x hx b
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) hm0
  · rw [Nat.mul_div_cancel' hd]
    omega

theorem same_B {E : Type} [Field E] [NumberField E] {σ : Gal(E/ℚ)}
    {q k : ℕ} [Fact q.Prime] (hn : 3 ≤ n)
    (hp : 2 < p) (hq : 2 < q) (hpn : Nat.Coprime p n) (hqn : Nat.Coprime q n)
    (hf : frob E σ p) (hg : frob E σ q) (he : Nat.ModEq (n*n^(k+1)) p q)
    (hc : ¬ omitted n (k+1) p) {z : 𝓞 E} (hz : IsPrimitiveRoot z n)
    (hr : ∀ j : ℕ, ∃ y : 𝓞 E, y^(n^(k+1)) = 1+z^j) :
    B p n = B q n := by
  obtain ⟨ho,hd,ht⟩ := same_arithmetic hn hp hq he
  let m := Nat.gcd (p^n.totient-1) (n^(k+1))
  have hm : m = Nat.gcd (q^n.totient-1) (n^(k+1)) := hd
  have hm0 : 0 < m := Nat.gcd_pos_of_pos_right _ (pow_pos (NeZero.pos n) _)
  have hdn : m ∣ n^(k+1) := Nat.gcd_dvd_right _ _
  have hdm : m ∣ p^n.totient-1 := Nat.gcd_dvd_left _ _
  have hdm' : m ∣ q^n.totient-1 := hm.symm ▸ Nat.gcd_dvd_left _ _
  have hpm := (Fact.out : p.Prime).coprime_iff_not_dvd.mp
    ((hpn.pow_right (k+1)).of_dvd_right hdn)
  have hqm := (Fact.out : q.Prime).coprime_iff_not_dvd.mp
    ((hqn.pow_right (k+1)).of_dvd_right hdn)
  have hc' := arithmetic hn hq (mt ho.mpr hc)
  rw [← hm] at ht hc'
  choose y hy using hr
  let x (j : ℕ) := y j ^ (n^(k+1)/m)
  have hx (j : ℕ) : (x j)^m = 1 + z^j := by
    unfold x
    rw [← pow_mul, Nat.div_mul_cancel hdn, hy]
  ext b
  rw [cut_part hf hpn hp hpm hm0 hdm (arithmetic hn hp hc) hz x hx,
      cut_part hg hqn hq hqm hm0 hdm' hc' hz x hx]
  apply exists_congr
  intro a
  refine and_congr_right fun _ => ?_
  apply forall_congr'
  intro j
  have hpow : (z^j)^n = 1 := by rw [pow_right_comm, hz.pow_eq_one, one_pow]
  rw [pow_eq_pow_of_modEq (ht.mul_right b.val) hpow]

/-- Densidad natural de cada corte sin ninguna hipótesis analítica adicional. -/
theorem finite_cut {n : ℕ} (hn : 3 ≤ n) (c k : ℕ) :
    ∃ d, Has (fun p => DucciSmallDensity.classAt n c p ∧ ¬ omitted n (k+1) p) d := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  have hl : 0 < n^(k+1) := pow_pos hn0 _
  have hnL : 0 < n*n^(k+1) := Nat.mul_pos hn0 hl
  have : NeZero (n*n^(k+1)) := ⟨hnL.ne'⟩
  refine with_field hn0 hl ?_
  intro E _ _ _ ζ z hζ hz hr
  apply by_fibers E _ (n*n^(k+1)+3)
  intro σ p q hp hq hp' hq' hf hg
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have h2p : 2 < p := by omega
  have h2q : 2 < q := by omega
  have hpn := Nat.not_dvd_of_pos_of_lt hnL (by omega : n*n^(k+1) < p)
  have hqn := Nat.not_dvd_of_pos_of_lt hnL (by omega : n*n^(k+1) < q)
  have hp0 : ¬ p ∣ n := fun h => hpn (h.trans (dvd_mul_right _ _))
  have hq0 : ¬ q ∣ n := fun h => hqn (h.trans (dvd_mul_right _ _))
  have h2pn : ¬ p ∣ 2*n := mt hp.dvd_mul.mp
    (not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) h2p,hp0⟩)
  have h2qn : ¬ q ∣ 2*n := mt hq.dvd_mul.mp
    (not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) h2q,hq0⟩)
  have he := common_residue hζ hpn hqn hf hg
  have ho := (same_arithmetic hn h2p h2q he).1
  by_cases hc : omitted n (k+1) p
  · simp only [← ho, hc, not_true_eq_false, and_false]
  have hb := same_B hn h2p h2q (hp.coprime_iff_not_dvd.mpr hp0)
    (hq.coprime_iff_not_dvd.mpr hq0) hf hg he hc hz hr
  have hcl : DucciRadical.closure p n = DucciRadical.closure q n := by
    unfold DucciRadical.closure
    rw [hb]
  constructor
  · rintro ⟨⟨_,_,hh⟩,_⟩
    exact ⟨⟨inferInstance,h2qn,hcl.symm.trans hh⟩,mt ho.mpr hc⟩
  · rintro ⟨⟨_,_,hh⟩,_⟩
    exact ⟨⟨inferInstance,h2pn,hcl.trans hh⟩,hc⟩

/-- Ducci II, thm:density. Las clases fuerte, débil y ausente tienen densidad
    entre todos los primos para cada longitud fija n ≥ 3. -/
theorem density {n : ℕ} (hn : 3 ≤ n) :
    ∃ s w a : ℝ, DucciSmallDensity.triple n s w a := by
  have h := DucciTailCover.classes ap hn (fun c _ => finite_cut hn c)
  obtain ⟨s,hs⟩ := h 2 (by decide)
  obtain ⟨w,hw⟩ := h 1 (by decide)
  obtain ⟨a,ha⟩ := h 0 (by decide)
  exact ⟨s,w,a,hs,hw,ha⟩

end DucciIIGeneral
#print axioms DucciIIGeneral.iterates
#print axioms DucciIIGeneral.lift_ratio
#print axioms DucciIIGeneral.lift_criterion
#print axioms DucciIIGeneral.same_B
#print axioms DucciIIGeneral.density
