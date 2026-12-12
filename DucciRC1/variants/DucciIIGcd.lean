module
public import Formalizations.Dynamics.Ducci.DucciTailCover

public section

namespace DucciIIGeneral

theorem arithmetic {p n k : ℕ} (hn : 3 ≤ n) (hp : 2 < p)
    (h : ¬ DucciTailCover.omitted n (k+1) p) :
    Nat.Coprime ((p^n.totient - 1) / Nat.gcd (p^n.totient - 1) (n^(k+1))) n := by
  let a := p^n.totient - 1
  let b := n^(k+1)
  let g := Nat.gcd a b
  have hn0 : n ≠ 0 := by omega
  have hb : 0 < b := pow_pos (Nat.pos_of_ne_zero hn0) _
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  have hp1 : 1 ≤ p^n.totient := pow_pos (by omega : 0 < p) n.totient
  have hcg : Nat.Coprime (a/g) (b/g) := Nat.coprime_div_gcd_div_gcd hg
  by_contra hc
  obtain ⟨ℓ, hℓ, hℓa, hℓn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hℓb : ¬ ℓ ∣ b/g := by
    intro hd
    exact hℓ.ne_one (Nat.eq_one_of_dvd_coprimes hcg hℓa hd)
  have hpow : ℓ^(k+1) ∣ g := by
    apply (hℓ.coprime_pow_of_not_dvd hℓb).symm.dvd_mul_right.mp
    rw [mul_comm g (b/g), Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
    exact pow_dvd_pow_of_dvd hℓn _
  have hza : (a : ZMod (ℓ^(k+1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hpow.trans (Nat.gcd_dvd_left _ _))
  apply h
  refine ⟨ℓ, Nat.mem_primeFactors.mpr ⟨hℓ, hℓn, hn0⟩, ?_⟩
  unfold DucciTailCover.Bad
  exact sub_eq_zero.mp (by simpa only [a, Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one] using hza)

theorem same_arithmetic {p q n k : ℕ} (hn : 3 ≤ n) (hp : 2 < p) (hq : 2 < q)
    (h : Nat.ModEq (n*n^(k+1)) p q) :
    (DucciTailCover.omitted n (k+1) p ↔ DucciTailCover.omitted n (k+1) q) ∧
      Nat.gcd (p^n.totient-1) (n^(k+1)) = Nat.gcd (q^n.totient-1) (n^(k+1)) ∧
      Nat.ModEq n ((p^n.totient-1) / Nat.gcd (p^n.totient-1) (n^(k+1)))
        ((q^n.totient-1) / Nat.gcd (q^n.totient-1) (n^(k+1))) := by
  let a := p^n.totient - 1
  let a' := q^n.totient - 1
  let b := n^(k+1)
  let g := Nat.gcd a b
  have hp1 : 1 ≤ p^n.totient := pow_pos (by omega : 0 < p) n.totient
  have hq1 : 1 ≤ q^n.totient := pow_pos (by omega : 0 < q) n.totient
  have hab : Nat.ModEq (n*b) a a' := (h.pow _).sub_right hp1 hq1
  have hbb : b ∣ n*b := dvd_mul_left _ _
  have hg' : g = Nat.gcd a' b := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd ((hab.dvd_iff ((Nat.gcd_dvd_right a b).trans hbb)).mp
        (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd ((hab.dvd_iff ((Nat.gcd_dvd_right a' b).trans hbb)).mpr
        (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
  have hgn : g ≠ 0 := (Nat.gcd_pos_of_pos_right a (pow_pos (by omega : 0 < n) (k+1))).ne'
  refine ⟨?_, hg', ?_⟩
  · unfold DucciTailCover.omitted
    apply exists_congr
    intro ℓ
    refine and_congr_right fun hℓ => ?_
    have hcast : (p : ZMod (ℓ^(k+1))) = (q : ZMod (ℓ^(k+1))) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (h.of_dvd ((pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hℓ) _).trans hbb))
    simp only [DucciTailCover.Bad, hcast]
  · change Nat.ModEq n (a/g) (a'/Nat.gcd a' b)
    rw [← hg']
    apply Nat.ModEq.mul_right_cancel' hgn
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
        Nat.div_mul_cancel (hg'.symm ▸ Nat.gcd_dvd_left a' b)]
    exact hab.of_dvd (Nat.mul_dvd_mul_left n (Nat.gcd_dvd_right a b))

end DucciIIGeneral

#print axioms DucciIIGeneral.arithmetic
#print axioms DucciIIGeneral.same_arithmetic
