module
public import Formalizations.Dynamics.Ducci.DucciSixFirst
public import Formalizations.Dynamics.Ducci.DucciFullOrder
public import Formalizations.Dynamics.Ducci.DucciPureThree

/-!
# Counting shift classes at length six, including powers of three


## Results and constructions

* `DucciSixSize.order`
* `DucciSixSize.pure`
* `DucciSixSize.card`
-/

@[expose] public section
noncomputable section
namespace DucciSixSize
open Papers.arxiv_2502_03345 DucciSixFirst DucciRadical DucciReversal DucciReturn

theorem order {m r : ℕ} [NeZero m] [NeZero r] (hr : 1 < r)
    (hc : Nat.Coprime 3 r) (hd : r ∣ m) : orderOf (H m 6) = 6 := by
  have : Fact (1 < r) := ⟨hr⟩
  refine (orderOf_eq_iff (by decide : 0 < 6)).mpr ⟨?_, ?_⟩
  · ext x : 1
    exact Subtype.ext ((H_pow x 6).trans (shift_iterate_self x.val))
  intro t ht ht0 he
  have hh := DucciReduce.down hd ((rel_iff m 6 0 t).mpr ((pow_zero _).trans he.symm))
  have ha : DucciSixWitness.A r = shift^[t] (DucciSixWitness.A r) :=
    hh ⟨_, DucciSixWitness.A_mem hc⟩
  interval_cases t
  · exact one_ne_zero (show (1 : ZMod r) = 0 from congrFun ha 0)
  · exact neg_ne_zero.mpr one_ne_zero (show -(1 : ZMod r) = 0 from congrFun ha 2)
  · exact one_ne_zero (show (1 : ZMod r) = 0 from congrFun ha 0)
  · exact one_ne_zero (show (1 : ZMod r) = 0 from congrFun ha 0)
  · exact one_ne_zero (show (1 : ZMod r) = 0 from congrFun ha 0)

theorem pure (l : ℕ) (hu : Nat.Coprime 1 6) : E 0 l 1 hu = 3^l := by
  have h : orderOf (4 : ZMod 1) = 1 := orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)
  unfold E
  rw [h, show DucciSignedOrder.period (M 0 1) (cop 0 1 hu) = 1 from DucciSignedOrder.period_one (by decide), Nat.lcm_one_left, Nat.lcm_one_left]

theorem card (k l u : ℕ) [NeZero u] (hu : Nat.Coprime u 6) (hm : 1 < 2^k * 3^l * u)
    (δ : ℕ) (hz : M k u = 1 → δ = 0)
    (hs : (3 : ZMod (M k u))^(E k l u hu) = (-1)^δ) :
    let m := 2^k * 3^l * u
    let b := E k l u hu + 3*δ
    let h := orderOf (H m 6)
    (B m 6).ncard = 6 / Nat.gcd 6 b ∧
    {g | (∃ t : ℕ, 0 < t ∧ D m 6 ^ t = g) ∧ (∃ j : ℕ, H m 6 ^ j = g)}.ncard =
      h / Nat.gcd h b := by
  obtain ⟨d, _, _, _, hf⟩ := first k l u hu
  have h := hf hm
  obtain ⟨h4,_,h3⟩ := (criterion k l u hu _ d).mp h.1
  have hfδ : First (2^k * 3^l * u) 6 (2*E k l u hu) (E k l u hu+3*δ) :=
    ⟨(criterion k l u hu _ δ).mpr ⟨h4, hs, h3⟩, h.2⟩
  constructor
  · by_cases hr : 1 < 2^k * u
    · have hc := ((by decide : Nat.Coprime 3 2).pow_right k).mul_right
        (hu.symm.of_dvd_left (by decide : 3 ∣ 6))
      exact DucciFullOrder.card hfδ (order hr hc (by rw [Nat.mul_right_comm]; exact Nat.dvd_mul_right _ _))
    have hu0 := NeZero.pos u
    have hu1 : u = 1 := by have := Nat.le_mul_of_pos_left u (by positivity : 0 < 2^k); omega
    subst u
    rw [mul_one] at hr
    have hk : k = 0 := by
      by_contra hn
      exact hr (one_lt_pow₀ (by decide : (1:ℕ) < 2) hn)
    subst k
    have hd := hz rfl
    subst δ
    simp only [pow_zero, one_mul, mul_one, pure, mul_zero, add_zero] at hm hfδ ⊢
    exact DucciPureThree.card (Nat.pos_of_ne_zero (by intro he; simp [he] at hm)) hfδ
  · simp only [First, rel_iff] at hfδ
    exact DucciActions.card _ _ _ _ hfδ.1 hfδ.2.1 hfδ.2.2
end DucciSixSize
