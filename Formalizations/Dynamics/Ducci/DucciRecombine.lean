module
public import Formalizations.Dynamics.Ducci.DucciRadPrep

/-!
# Recombining periodic relations across prime-power factors


## Results and constructions

* `DucciRecombine.combine`
-/

@[expose] public section
namespace DucciRecombine
open Papers.arxiv_2502_03345 DucciStride DucciReduce

theorem combine {m n a b : ℕ} [NeZero m]
    (h : ∀ p ∈ m.primeFactors, ∀ [NeZero (p ^ m.factorization p)],
      Rel (p ^ m.factorization p) n a b) : Rel m n a b := by
  intro x
  apply sub_eq_zero.mp
  let z := map^[a] x.val - shift^[b] x.val
  change z = 0
  funext i
  have hd : m ∣ (z i).val := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p k hp hpk
    by_cases hk : k = 0
    · simp [hk]
    have hm := NeZero.ne m
    have mem := (Nat.mem_primeFactors_of_ne_zero hm).mpr
      ⟨hp, (dvd_pow_self p hk).trans hpk⟩
    have : NeZero (p ^ m.factorization p) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have he := h p mem ⟨_, cycle_cast (Nat.ordProj_dvd m p) x⟩
    have hc : castTuple (Nat.ordProj_dvd m p) z = 0 := by
      unfold z
      rw [_root_.map_sub, sub_eq_zero, ← map_iterate_castTuple, ← shiftZPow_ofNat,
        ← shiftZPow_castTuple, shiftZPow_ofNat]
      exact he
    apply ((hp.pow_dvd_iff_dvd_ordProj hm).mp hpk).trans
    rw [← ZMod.natCast_eq_zero_iff]
    have hz : ZMod.castHom (Nat.ordProj_dvd m p) (ZMod (ordProj[p] m))
        ((z i).val : ZMod m) = 0 := by
      rw [ZMod.natCast_zmod_val]
      exact congrFun hc i
    rwa [map_natCast] at hz
  exact (ZMod.natCast_zmod_val (z i)).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd)

end DucciRecombine
