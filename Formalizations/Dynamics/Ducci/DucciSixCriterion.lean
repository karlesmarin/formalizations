module
public import Formalizations.Dynamics.Ducci.DucciSixLocal

/-!
# Necessary and sufficient conditions on primary factors at length six


## Results and constructions

* `DucciSixCriterion.turn`
* `DucciSixCriterion.necessary`
* `DucciSixCriterion.enough`
* `DucciSixCriterion.two`
* `DucciSixCriterion.three`
* `DucciSixCriterion.four`
-/

@[expose] public section
noncomputable section
namespace DucciSixCriterion
open Papers.arxiv_2502_03345 DucciFitting DucciSixWitness DucciSixLocal DucciWPowers DucciStride
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem turn (x : X m 6) (δ : ℕ) :
    shift^[3*δ] x = if Even δ then x else shift^[3] x := by
  have hp : Function.IsPeriodicPt shift 6 x := shift_iterate_self x
  rw [← hp.iterate_mod_apply]
  simp only [Nat.even_iff]
  split
  · rw [show 3*δ % 6 = 0 by omega]; rfl
  · rw [show 3*δ % 6 = 3 by omega]

theorem necessary (hm : Nat.Coprime 3 m) (e δ : ℕ) (h : Rel m 6 (2*e) (3*δ+e)) :
    (3 : ZMod (2*m)) ^ e = (-1)^δ := by
  have hs : S (A m) = 0 := by
    funext i
    fin_cases i
    · change (1:ZMod m) + -1 + 0 = 0; simp
    · change (0:ZMod m) + 0 + 0 = 0; simp
    · change (-1:ZMod m) + 0 + 1 = 0; simp
    · change (0:ZMod m) + 0 + 0 = 0; simp
    · change (0:ZMod m) + 1 + -1 = 0; simp
    · change (0:ZMod m) + 0 + 0 = 0; simp
  have ha := (bin (A m) hs e δ).mp (h ⟨_, A_mem hm⟩)
  rw [turn] at ha
  have h0 := congrFun ha 0
  rw [← DucciSigns.coeff]
  split_ifs at * <;> simp_all only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show A m 0 = 1 from rfl, show shift^[3] (A m) 0 = 0 from rfl, mul_one, mul_zero, add_zero]

omit [NeZero m] in
theorem enough (e δ : ℕ) (h : (3 : ZMod (2*m)) ^ e = (-1)^δ)
    (x : X m 6) (hx : S x = 0) : map^[2*e] x = shift^[3*δ+e] x := by
  rw [bin x hx, turn, DucciSigns.second_mod, (DucciSigns.coeff m e δ).mpr h]
  split <;> simp

theorem two (k e δ : ℕ) :
    Rel (2^k) 6 (2*e) (3*δ+e) ↔ (3 : ZMod (2^(k+1))) ^ e = (-1)^δ := by
  rw [pow_succ']
  exact ⟨necessary ((by decide : Nat.Coprime 3 2).pow_right k) e δ,
    fun h x => enough e δ h _ (DucciSixStable.even_sum x)⟩

theorem three (l e δ : ℕ) : Rel (3^l) 6 (2*e) (3*δ+e) ↔ 3^l ∣ e := by
  rw [← DucciThreeValuation.coeff]
  constructor
  · intro h
    let v : cycleSubgroup (3^l) 6 := ⟨_, B_mem ((by decide : Nat.Coprime 2 3).pow_right l)⟩
    have hh := congrFun ((tern v e δ).mp (h v)) 0
    change (threeCoeff e : ZMod (3^l)) * (1+0+0) = 0 at hh
    simpa using hh
  · intro h v
    rw [tern, h, zero_smul]

theorem four (hm : Nat.Coprime 2 m) (e δ : ℕ) (h : Rel m 6 (2*e) (3*δ+e)) :
    (4 : ZMod m)^e = 1 := by
  let v : X m 6 := fun _ => 1
  have hs : Function.IsFixedPt shift v := rfl
  have hd (t : ℕ) : map^[t] v = fun _ => (2 : ZMod m)^t := by
    induction t with
    | zero => funext i; exact (pow_zero _).symm
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      funext i
      change (2 : ZMod m)^t + 2^t = 2^(t+1)
      rw [pow_succ, mul_two]
  have hh : map^[2*e] v = v := (h ⟨_, stable_three hm v (hs.iterate 3)⟩).trans (hs.iterate _)
  rw [hd, pow_mul, show (2 : ZMod m)^2 = 4 by norm_num] at hh
  exact congrFun hh 0
end DucciSixCriterion
