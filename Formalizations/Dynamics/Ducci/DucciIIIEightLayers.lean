module
public import Formalizations.Dynamics.Ducci.DucciIIIEightSplit
public import Formalizations.Dynamics.Ducci.DucciIIIDensity
import Mathlib.Tactic.FieldSimp

/-!
# Exact layers at length eight under the complete splitting density hypothesis


## Results and constructions

* `DucciIIIEightLayers.exact_at`
* `DucciIIIEightLayers.box_density`
* `DucciIIIEightLayers.difference`
* `DucciIIIEightLayers.tail`
* `DucciIIIEightLayers.eight`
* `DucciIIIEightLayers.four`
* `DucciIIIEightLayers.two`
-/

@[expose] public section
noncomputable section
namespace DucciIIIEightLayers
open DucciIIIChebotarev DucciIIIEightSize DucciIIIEightSplit DucciIIIDensity
open DucciPrimeDensity DucciRadical
open scoped Classical

variable {k i j : ℕ}

def layer (k p : ℕ) := 2^k ∣ p-1 ∧ ¬ 2^(k+1) ∣ p-1
def part (k : ℕ) (P : ℕ → Prop) (p : ℕ) := P p ∧ layer k p
def weight (k : ℕ) : ℝ := 1 / (2^k * 4^(k-1))

theorem exact_at {p : ℕ} (hp : 2 < p) (h : layer k p) : (p-1).factorization 2 = k := by
  unfold layer at h
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p-1 ≠ 0),
    Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p-1 ≠ 0)] at h
  omega

theorem box_density (h : Splitting) (hk : 4 ≤ k) (hi : i ≤ j) (hj : j < k) :
    Has (part k (box i j)) (2^i * 2^j * weight k) := by
  let a := k-1-i
  let b := k-1-j
  have h1 : a+i = k-1 := by unfold a; omega
  have h2 : b+j = k-1 := by unfold b; omega
  have hb : b ≤ a := by omega
  have ha : a < k := by omega
  have lo := density h hk hb ha
  have hi' := density (d := k+1) h (by omega) hb (by omega)
  have hh := lo.diff hi' (fun p hh =>
    ⟨(pow_dvd_pow 2 (show k ≤ k+1 by omega)).trans hh.1,hh.2⟩)
  have he : 1 / ((2:ℝ)^(k-1)*(2^a*2^b)) - 1 / ((2:ℝ)^(k+1-1)*(2^a*2^b)) =
      2^i * 2^j * weight k := by
    have hc : (4:ℝ)^(k-1) = (2^a * 2^i)*(2^b * 2^j) := by
      rw [← pow_add, ← pow_add, h1, h2, ← mul_pow]
      norm_num
    have he : (2:ℝ)^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [weight, hc, Nat.add_sub_cancel, he]
    field_simp
    ring
  rw [he] at hh
  refine hh.congr 3 fun p hp _ => ?_
  unfold part level box
  by_cases hl : layer k p
  · rw [exact_at hp hl]
    simp only [hl, hl.1, hl.2, false_and, not_false_eq_true, and_true, true_and]
    omega
  · have hs : 2^k ∣ p-1 → 2^(k+1) ∣ p-1 := fun hd => by
      by_contra hn
      exact hl ⟨hd,hn⟩
    tauto

theorem difference (h : Splitting) (hk : 4 ≤ k)
    {l m : ℕ} (hi : i ≤ j) (hj : j < k) (hl : l ≤ m) (hli : l ≤ i) (hm : m ≤ j) :
    Has (part k (fun p => box i j p ∧ ¬ box l m p))
      ((2^i*2^j - 2^l*2^m) * weight k) := by
  have hh := (box_density h hk hi hj).diff (box_density h hk hl (hm.trans_lt hj))
    (fun p hp => ⟨⟨hp.1.1.trans hli,hp.1.2.trans hm⟩,hp.2⟩)
  rw [sub_mul]
  exact hh.congr 0 (by intros; unfold part; tauto)

theorem tail (h : Splitting) (hk : 4 ≤ k) (hl : 3 ≤ j) (hj : j < k) :
    Has (part k (fun p => 4 ≤ peak p ∧ r p < peak p ∧ peak p ≤ j))
      ((4^j - 64) / 3 * weight k) := by
  induction j, hl using Nat.le_induction with
  | base =>
    rw [show ((4:ℝ)^3-64)/3 = 0 by norm_num, zero_mul]
    refine DucciPrimeDensity.none.congr 0 fun p _ _ => ⟨False.elim, fun hp => ?_⟩
    exact (by omega : ¬ 4 ≤ 3) (hp.1.1.trans hp.1.2.2)
  | succ j hj' ih =>
    have he := difference (i := j) (j := j+1) (l := j) (m := j)
      h hk (by omega) hj le_rfl le_rfl (by omega)
    have hh := union (ih (by omega)) he (by
      intro p hp hq
      exact hq.1.2 ⟨hq.1.1.1,hp.1.2.2⟩)
    have hw : (4^j - 64) / 3 * weight k + (2^j*2^(j+1) - 2^j*2^j) * weight k =
        (4^(j+1) - 64) / 3 * weight k := by
      rw [pow_succ, pow_succ]
      have h4 : (4:ℝ)^j = 2^j * 2^j := by rw [← mul_pow]; norm_num
      rw [h4]
      ring
    rw [hw] at hh
    refine hh.congr 0 fun p _ _ => ?_
    unfold part box
    by_cases hn : layer k p <;> simp only [hn, and_true, and_false, or_self]
    omega

theorem eight (h : Splitting) (hk : 4 ≤ k) :
    Has (part k (sizeAt 8 8)) (2 * weight k) := by
  have hh := box_density (i := 0) (j := 1) h hk (by decide) (by omega)
  rw [pow_zero, one_mul, pow_one] at hh
  refine hh.congr 17 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  unfold part
  rw [size_iff (by decide : 0 < 8) hp, (table (show p ≠ 2 by omega)).1]

theorem four (h : Splitting) (hk : 4 ≤ k) :
    Has (part k (sizeAt 8 4)) (6 * weight k) := by
  have hh := difference (i := 1) (j := 2) (l := 0) (m := 1)
    h hk (by decide) (by omega) (by decide) (by decide) (by decide)
  rw [show (2:ℝ)^1*2^2 - 2^0*2^1 = 6 by norm_num] at hh
  refine hh.congr 17 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  unfold part
  rw [size_iff (by decide : 0 < 8) hp, (table (show p ≠ 2 by omega)).2.1]

theorem two (h : Splitting) (hk : 4 ≤ k) :
    Has (part k (sizeAt 8 2)) ((1 / 2^k - 40 * weight k) / 3) := by
  have ho := difference (i := 2) (j := 2) (l := 1) (m := 2)
    h hk (by decide) (by omega) (by decide) (by decide) (by decide)
  have he := tail (j := k-1) h hk (by omega) (by omega)
  have hh := union ho he (by
    intro p hp hq
    have := hp.1.1.2
    have := hq.1.1
    omega)
  have heq : ((2:ℝ)^2*2^2 - 2^1*2^2)*weight k + (4^(k-1)-64)/3*weight k =
      (1 / 2^k - 40 * weight k) / 3 := by
    unfold weight
    field_simp
    ring
  rw [heq] at hh
  refine hh.congr 17 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  unfold part
  rw [size_iff (by decide : 0 < 8) hp, (table (show p ≠ 2 by omega)).2.2.1]
  by_cases hl : layer k p
  · have hb := bound (by omega : 2 < p) hk hl.1
    rw [exact_at (by omega) hl] at hb
    have hm : peak p ≤ k-1 := by omega
    tauto
  · tauto

end DucciIIIEightLayers
