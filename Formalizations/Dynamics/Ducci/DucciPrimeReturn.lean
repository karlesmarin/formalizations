module
public import Formalizations.Dynamics.Ducci.DucciFourier
public import Formalizations.Dynamics.Ducci.DucciRatios
public import Formalizations.Dynamics.Ducci.DucciPhase

/-!
# Common phases and ratios of Fourier coordinates over finite fields


## Results and constructions

* `DucciPrimeReturn.phase`
* `DucciPrimeReturn.ratios`
-/

@[expose] public section
noncomputable section
namespace DucciPrimeReturn
open DucciReversal DucciRadical DucciReturn DucciRatios

variable {p n : ℕ} [Fact p.Prime] [NeZero n] {F : Type*} [Field F] [CharP F p] {z : F}
variable (hn : 3 ≤ n) (hp : ¬ p ∣ 2*n) (hz : IsPrimitiveRoot z n)

include hn hp hz in
theorem phase {d : ℕ} (hd : d ∣ Nat.gcd n (orderOf (D p n))) :
    d ∣ (B p n).ncard ↔ ∃ j : ℕ, Nat.Coprime j d ∧
      ∀ w : F, w^n = 1 → 1+w ≠ 0 → (1+w)^(orderOf (D p n)/d) = w^((n/d)*j) := by
  have hc := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h : p ∣ n => hp (h.trans (Nat.dvd_mul_left n 2)))
  obtain ⟨hdn, hdp⟩ := Nat.dvd_gcd_iff.mp hd
  simp only [DucciPhase.phase (DucciPrimeOrder.full hn hp) hdp hdn,
    DucciFourier.rel (ZMod.castHom (dvd_refl p) F) hz hc]

include hn hp hz in
theorem ratios [Finite F] :
    let t := T n z
    let L := orderOf ((1+z)^t)
    (B p n).ncard = Nat.gcd n L ∧ ∃ b : ℕ, First p n (t*L/Nat.gcd n L) b := by
  intro t L
  have hc := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h : p ∣ n => hp (h.trans (Nat.dvd_mul_left n 2)))
  have he (a b : ℕ) : DucciStride.Rel p n a b ↔ t ∣ a ∧ (1+z)^a = z^b :=
    (DucciFourier.rel (ZMod.castHom (dvd_refl p) F) hz hc a b).trans (phase_iff hn hz a b)
  obtain ⟨ha, ⟨b,hb,hc'⟩, hmin⟩ :=
    DucciRatioOrder.first (T_pos hn hz) (one_add_ne_zero hn hz) hz (NeZero.pos n)
  have hf : First p n (t*(L/Nat.gcd n L)) b := by
    refine ⟨(he _ _).mpr ⟨Nat.dvd_mul_right _ _, hb⟩, ha, ?_⟩
    intro a j ht h
    obtain ⟨h1,h2⟩ := (he a j).mp h
    exact Nat.le_of_dvd ht (hmin a j h1 h2)
  rw [Nat.mul_div_assoc t (Nat.gcd_dvd_right n L)]
  exact ⟨(DucciFullOrder.card hf (DucciPrimeOrder.full hn hp)).trans hc', b, hf⟩

end DucciPrimeReturn
