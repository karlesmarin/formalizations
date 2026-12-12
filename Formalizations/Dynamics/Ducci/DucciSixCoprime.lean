module
public import Formalizations.Dynamics.Ducci.DucciSixWitness

/-!
# Sufficiency of the length-six conditions on the factor coprime to six


## Results and constructions

* `DucciSixCoprime.sufficient`
-/

@[expose] public section
namespace DucciSixCoprime
open Papers.arxiv_2502_03345 DucciFitting DucciSixWitness

theorem sufficient {m e δ : ℕ} [NeZero m] (hm : Nat.Coprime 3 m)
    (h : ∀ x : X m 6, S x = 0 → map^[2*e] x = shift^[3*δ+e] x)
    (h4 : (4 : ZMod m)^e = 1) : DucciStride.Rel m 6 (2*e) (3*δ+e) := by
  intro x
  let y := S x.val
  have hs : shift y = y := by
    obtain ⟨v, hv⟩ := DucciFitting.bijective.2 x
    have h2 : shift (shift (S v.val)) = S v.val := by
      change shift^[2] (S v.val) = S v.val
      unfold S
      rw [shift_iterate_add, shift_iterate_add, ← Function.iterate_add_apply shift 2 2,
        ← Function.iterate_add_apply shift 2 4, shift_iterate_self, add_comm _ v.val, add_assoc]
    have hy : y = map (S v.val) := by
      unfold y
      rw [← hv]
      change S (map v.val) = map (S v.val)
      unfold S
      rw [Papers.arxiv_2502_03345.map_add, Papers.arxiv_2502_03345.map_add,
        (Function.Commute.iterate_right (map_shift (n := 6) (R := ZMod m)) 2) _,
        (Function.Commute.iterate_right (map_shift (n := 6) (R := ZMod m)) 4) _]
    rw [hy, map_eq_add_shift, shift_add, h2, add_comm]
  have hf (r : ℕ) : shift^[r] y = y :=
    Function.IsFixedPt.iterate (show Function.IsFixedPt shift y from hs) r
  have hd : map y = (2 : ZMod m) • y := by rw [map_eq_add_shift, hs, two_smul]
  have hi (r : ℕ) : map^[r] y = (2 : ZMod m)^r • y := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply, hd, map_iterate_smul, ih, smul_smul, pow_succ']
  have hz : S ((3 : ℕ) • x.val - y) = 0 := by
    rw [S, ← shiftZPow_ofNat 2, ← shiftZPow_ofNat 4, shiftZPow_sub_vec, shiftZPow_sub_vec]
    simp only [shiftZPow_ofNat, shift_iterate_smul, hf]
    unfold y S
    abel
  have h3 : map^[2*e] ((3 : ℕ) • x.val) = shift^[3*δ+e] ((3 : ℕ) • x.val) := by
    rw [← sub_add_cancel ((3 : ℕ) • x.val) y, map_iterate_add, shift_iterate_add,
      h _ hz, hi, hf, pow_mul, show (2 : ZMod m)^2 = 4 by norm_num, h4, one_smul]
  rw [map_iterate_smul, shift_iterate_smul] at h3
  funext i
  apply ((ZMod.isUnit_iff_coprime 3 m).mpr hm).mul_left_cancel
  simpa only [Pi.smul_apply, nsmul_eq_mul] using congrFun h3 i

end DucciSixCoprime
