module
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Tactic.Linarith

/-!
# Convergence of proportions from truncations and bounds on the omitted terms


## Results and constructions

* `DucciDensity.limit_eventually`
* `DucciDensity.limit`
-/

@[expose] public section
namespace DucciDensity
open Filter
open scoped Topology

variable (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (δ b : ℕ → ℝ) (err : ℕ → ℕ → ℝ)
  (hg : ∀ k, Tendsto (g k) atTop (𝓝 (δ k))) (he : ∀ k, Tendsto (err k) atTop (𝓝 0))
  (hb : Tendsto b atTop (𝓝 0))
include hg he hb

theorem limit_eventually
    (h : ∀ k, ∀ᶠ X in atTop, 0 ≤ f X - g k X ∧ f X - g k X ≤ b k + err k X) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) ∧ ∀ k, 0 ≤ L - δ k ∧ L - δ k ≤ b k := by
  have hc : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hq : 0 < ε / 4 := by linarith
    obtain ⟨k, hk⟩ := (hb.eventually (gt_mem_nhds hq)).exists
    have strip : ∀ᶠ X in atTop, δ k - ε / 4 < f X ∧ f X < δ k + 3 * (ε / 4) := by
      filter_upwards [Metric.tendsto_nhds.mp (hg k) _ hq,
        (he k).eventually (gt_mem_nhds hq), h k] with X hgX heX hX
      rw [Real.dist_eq, abs_lt] at hgX
      constructor <;> linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp strip
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hN i hi, hN j hj]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL, fun k => ?_⟩
  have hu : Tendsto (fun X => b k + err k X) atTop (𝓝 (b k)) := by
    simpa only [add_zero] using (he k).const_add (b k)
  exact ⟨ge_of_tendsto (hL.sub (hg k)) ((h k).mono fun _ ht => ht.1),
    le_of_tendsto_of_tendsto (hL.sub (hg k)) hu ((h k).mono fun _ ht => ht.2)⟩

theorem limit
    (h : ∀ k X, 0 ≤ f X - g k X ∧ f X - g k X ≤ b k + err k X) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) ∧ ∀ k, 0 ≤ L - δ k ∧ L - δ k ≤ b k :=
  limit_eventually f g δ b err hg he hb (fun k => Eventually.of_forall (h k))

end DucciDensity
