module
public import Formalizations.Dynamics.Ducci.DucciSixCriterion
public import Formalizations.Dynamics.Ducci.DucciSixCoprime
public import Formalizations.Dynamics.Ducci.DucciSixCRT
public import Formalizations.Dynamics.Ducci.DucciSixParity
public import Formalizations.Dynamics.Ducci.DucciSignedOrder

/-!
# First returns at length six for general positive moduli


## Results and constructions

* `DucciSixFirst.cop`
* `DucciSixFirst.pos`
* `DucciSixFirst.criterion`
* `DucciSixFirst.admissible`
* `DucciSixFirst.first`
* `DucciSixFirst.trivial_modulus`
-/

@[expose] public section
noncomputable section
namespace DucciSixFirst
open DucciStride DucciReversal DucciReturn DucciSixCriterion DucciSignedOrder
variable (k l u : ℕ) [NeZero u] (hu : Nat.Coprime u 6)
def M : ℕ := if k = 0 then u else 2^(k+1)*u
instance : NeZero (M k u) := by unfold M; split <;> infer_instance
include hu in
omit [NeZero u] in
theorem cop : Nat.Coprime 3 (M k u) := by
  have h := hu.symm.of_dvd_left (by decide : 3 ∣ 6)
  unfold M
  split
  · exact h
  · exact ((by decide : Nat.Coprime 3 2).pow_right _).mul_right h

def E := Nat.lcm (Nat.lcm (orderOf (4 : ZMod u)) (period (M k u) (cop k u hu))) (3^l)

theorem pos : 0 < E k l u hu := by
  apply Nat.lcm_pos _ (by positivity)
  apply Nat.lcm_pos _ (period_pos _ _)
  have hc : Nat.Coprime 4 u := (hu.symm.of_dvd_left (by decide : 2 ∣ 6)).pow_left 2
  have h := orderOf_pos (ZMod.unitOfCoprime 4 hc)
  rw [← orderOf_units] at h
  simpa using h

include hu in
theorem criterion (e δ : ℕ) :
    Rel (2^k * 3^l * u) 6 (2*e) (e+3*δ) ↔
      (4 : ZMod u)^e = 1 ∧ (3 : ZMod (M k u))^e = (-1)^δ ∧ 3^l ∣ e := by
  have h2 := hu.symm.of_dvd_left (by decide : 2 ∣ 6)
  have h3 := hu.symm.of_dvd_left (by decide : 3 ∣ 6)
  have odd := DucciSigns.odd u e δ (Nat.coprime_two_right.mp h2.symm)
  have hu' : Rel u 6 (2*e) (3*δ+e) ↔
      (4 : ZMod u)^e = 1 ∧ (3 : ZMod u)^e = (-1)^δ :=
    ⟨fun h => ⟨four h2 e δ h, odd.mp (necessary h3 e δ h)⟩,
      fun h => DucciSixCoprime.sufficient h3 (enough e δ (odd.mpr h.2)) h.1⟩
  have hs : (3 : ZMod (M k u))^e = (-1)^δ ↔
      (3 : ZMod (2^(k+1)))^e = (-1)^δ ∧ (3 : ZMod u)^e = (-1)^δ := by
    by_cases hk : k = 0
    · subst k
      have hh : (3 : ZMod (2^(0+1)))^e = (-1)^δ := by
        rw [show (3 : ZMod (2^(0+1))) = 1 by decide, show (-1 : ZMod (2^(0+1))) = 1 by decide,
          one_pow, one_pow]
      rw [show M 0 u = u from rfl, and_iff_right hh]
    · rw [M, ite_eq_right hk, DucciSixCRT.sign k u e δ hu]
  rw [Nat.add_comm e, DucciSixCRT.rel k l u _ _ hu, two, three, hu', hs]
  tauto

theorem admissible (e : ℕ) :
    (∃ δ, Rel (2^k * 3^l * u) 6 (2*e) (e+3*δ)) ↔ E k l u hu ∣ e := by
  simp only [criterion k l u hu, E, Nat.lcm_dvd_iff, period_dvd_iff,
    orderOf_dvd_iff_pow_eq_one]
  grind

theorem first :
    ∃ δ : ℕ, (M k u = 1 → δ = 0) ∧ δ < 2 ∧
      (3 : ZMod (M k u))^(E k l u hu) = (-1)^δ ∧
      (1 < 2^k * 3^l * u → First (2^k * 3^l * u) 6 (2*E k l u hu) (E k l u hu+3*δ)) := by
  let e := E k l u hu
  obtain ⟨d,hd⟩ := (admissible k l u hu e).mpr dvd_rfl
  obtain ⟨h4,hs,h3⟩ := (criterion k l u hu e d).mp hd
  obtain ⟨δ, hz, hδ, he⟩ : ∃ δ : ℕ, (M k u = 1 → δ = 0) ∧ δ < 2 ∧
      (3 : ZMod (M k u))^e = (-1)^δ := by
    by_cases hm : M k u = 1
    · refine ⟨0, fun _ => rfl, by decide, ?_⟩
      rw [hm]
      exact Subsingleton.elim _ _
    · refine ⟨d%2, fun h => (hm h).elim, by omega, ?_⟩
      rw [hs, neg_one_pow_eq_ite, neg_one_pow_eq_ite]
      simp only [Nat.even_iff, Nat.mod_mod]
  refine ⟨δ,hz,hδ,he, fun hm => ⟨(criterion k l u hu e δ).mpr ⟨h4, he, h3⟩,
    Nat.mul_pos (by decide) (pos k l u hu), ?_⟩⟩
  intro t j ht hr
  obtain ⟨f, r, rfl, hj⟩ := DucciSixParity.parity hm hr
  have ho : orderOf (H (2^k * 3^l * u) 6) ∣ 6 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    ext x : 1
    exact Subtype.ext ((H_pow x 6).trans (Papers.arxiv_2502_03345.shift_iterate_self x.val))
  rw [rel_iff, pow_eq_pow_iff_modEq.mpr (hj.of_dvd ho)] at hr
  have hh := (admissible k l u hu f).mp ⟨r, (rel_iff _ _ _ _).mpr hr⟩
  exact Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hh)

theorem trivial_modulus : First 1 6 1 0 :=
  ⟨fun _ => Subsingleton.elim _ _, by decide, fun _ _ ht _ => ht⟩
end DucciSixFirst
