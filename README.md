# 🧮 Formalizations

[![build](https://github.com/karlesmarin/formalizations/actions/workflows/build.yml/badge.svg)](https://github.com/karlesmarin/formalizations/actions/workflows/build.yml)

Lean 4 formalizations by Carles Marín, built on [Mathlib](https://github.com/leanprover-community/mathlib4) and
organized the same way: by mathematical area, one topic per file, every file with a module docstring listing its main
results.

- 🔧 Lean `v4.35.0`; Mathlib pinned in `lakefile.toml` (commit `f0b4c81`). Package version `0.19.2`.
- ✅ No `sorry`, no `native_decide`, no new axioms (the only exceptions are the comparator challenges
  `FormalizationsTest/Comparator/Challenge*.lean`: they state the trusted statements with `sorry` by design, are not
  part of any build target, and `lake comparator` checks the solutions against them).
  All 7511 main results depend only on the standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), checked by `scripts/check_axioms.sh` on every push (CI).
  The choice-free core of `SetTheory.Ordinal.Gentzen` depends on `propext` alone.
- 🔬 Most files are the machine-checked core of a research note: the identities and finite certificates a paper
  relies on. The paper says exactly which statements are formalized and which are not.
- 📦 Every module opens with `@[expose] public section`: all its declarations are public and all its definitions
  can be unfolded from other files. This is a deliberate choice, not an oversight. Mathlib asks new files to expose
  only the definitions whose bodies are needed elsewhere, which pays off in a library with many contributors and
  dependents (fewer rebuilds when a definition changes). This repository is an archive of results, not a library
  that others build on daily: its definitions rarely change, proofs are never exposed either way, and correctness
  does not depend on the choice.

🦉 **Isabelle/HOL.** Some results are also formalized in Isabelle (ports of Lean modules, and entries prepared for
the Archive of Formal Proofs); see [`Isabelle/README.md`](Isabelle/README.md). They are built separately from Lean.

🐦 **Agda.** Some results are formalized in Agda (`--safe --without-K`, built-ins only, no postulates); see
[`Agda/README.md`](Agda/README.md). Each folder has its own pinned Docker image and check script with negative
controls, run by the [agda workflow](.github/workflows/agda.yml).

📐 **Transformer attention, Part I.** An [Isabelle2026/AFP session](Isabelle/TransformerAttentionPartI/)
formalizes eight groups of conditional results on finite attention laws,
instrument calibration, truncation, softmax stability and a Ci–RoPE integral
bridge. Its 300 named facts passed a kernel dependency audit and a negative
control. The [overlap review](Isabelle/TransformerAttentionPartI/COINCIDENCIAS_FORMALIZATIONS.md)
identifies the Padé, MaxEnt and entropy results already present in Lean.

📖 **API documentation** of every declaration (doc-gen4, rebuilt on every push):
<https://karlesmarin.github.io/formalizations/docs/>

## 🚀 Using it

```
git clone https://github.com/karlesmarin/formalizations.git
cd formalizations
lake exe cache get
lake build
```

Import everything with `import Formalizations`, or a single file, e.g.
`import Formalizations.RingTheory.DGH.Epsilon0`.

## 💎 Reusable layer

Most of the archive is organized by paper. On top of it, `Formalizations.Reusable` is a small layer of general
statements, phrased with Mathlib concepts or public archive definitions, under stable names `Formalizations.Reusable.<name>`. Each one is
proved by the archive theorem it re-exposes, so its provenance stays traceable; the archive itself is unchanged.
The manifest [`Formalizations/Reusable/manifest.toml`](Formalizations/Reusable/manifest.toml) gives, for each entry, an
English statement, the area (MSC), the minimal import, the archive module, the paper, the classical reference and
whether it is a candidate for Mathlib, and its role: `API` (a lemma to import and use inside other proofs) or
`showcase` (a classical theorem, more often consulted than imported). Compiled usage examples, one file per area with
that area's minimal import, are in `FormalizationsTest/Reusable<Area>Example.lean` (e.g.
[`ReusableAnalysisExample.lean`](FormalizationsTest/ReusableAnalysisExample.lean)); the CI compiles every one.

Install directly from GitHub (Reservoir indexing pending). To use a theorem from another Lake project on the same Lean
and Mathlib versions (Lean `v4.35.0`, Mathlib `f0b4c81`):

0. Create the project (skip this in an existing project on the same versions):

   ```sh
   lake +leanprover/lean4:v4.35.0 new myproject std.toml
   cd myproject
   ```

   Use the standard template, not `math`: the `math` template adds its own Mathlib requirement pinned to the Lean
   release tag (`v4.35.0`, Mathlib commit `56a0058`), not to the commit this package is built and tested with
   (`f0b4c81`), so you would get a second, different Mathlib. Mathlib comes in through this package.

1. Add the dependency to its `lakefile.toml`:

   ```toml
   [[require]]
   name = "formalizations"
   git = "https://github.com/karlesmarin/formalizations"
   rev = "v0.19.2"
   ```

2. In a file of the project (here `Example.lean`), import the minimal module, the area of the theorem (column
   "Import" below):

   ```lean
   import Formalizations.Reusable.Analysis
   ```

3. Paste the example (this one is in `FormalizationsTest/ReusableAnalysisExample.lean`):

   ```lean
   open Formalizations.Reusable Real Set

   /-- The product of sines for `n = 6`. -/
   example : ∏ k ∈ Finset.Ico (1 : ℕ) 6, 2 * Real.sin (k * π / 6) = 6 := by
     have := prod_two_sin_mul_pi_div 6 (by norm_num)
     push_cast at this
     exact this
   ```

4. Fetch and check:

   ```sh
   lake update
   lake lean Example.lean
   ```

   `lake update` fetches this package and Mathlib, and Mathlib's update hook downloads the compiled Mathlib (it runs
   `lake exe cache get`). `lake lean Example.lean` builds the imports of the file and checks it; for a release with
   prebuilt archives (see below) it downloads this package's build instead of compiling it. If the file belongs to a
   `lean_lib` of your project, `lake build <lib>` does the same. Avoid a bare `lake build` in a project from the
   standard template: its default target is the executable, whose link compiles every imported Mathlib module to
   native code. `lake env lean Example.lean` builds nothing: it only works once the imports are built.

**Prebuilt archives.** `lakefile.toml` sets `preferReleaseBuild = true`: when this package is a dependency, Lake first
tries to download `formalizations-<platform>.tar.gz` from the GitHub release of the required tag and builds from
source only if that fails. The workflow `.github/workflows/release.yml` attaches one archive for Linux and one
for Windows to each published release; on macOS Lake builds from source.

Alternative to step 2: `import Formalizations.Reusable` imports the whole layer (all areas).

**Stability policy.** The names under `Formalizations.Reusable` are not removed within the 0.x series. If a signature
has to change incompatibly, the old name stays as a `deprecated` alias for two releases. This is the maintainer's
commitment; Lake does not enforce it.

| Name (`Formalizations.Reusable.…`) | Role | Statement | Import (`Formalizations.Reusable.…`) | Archive theorem |
|---|---|---|---|---|
| `pappus_hexagon` | 🔌 `API` | Pappus's hexagon theorem in homogeneous coordinates over any commutative ring | 📐 `Geometry` | `Pappus.pappus` |
| `wolstenholme_defect_eq_sq_add_sq` | 🏛️ `showcase` | If `A + B + C = π`, the defect of Wolstenholme's inequality is `(x − z cos B − y cos C)² + (z sin B − y sin C)²` | 📐 `Geometry` | `WolstenholmeInequality.sub_eq_sq_add_sq` |
| `torricelli_trumpet` | 🏛️ `showcase` | The revolution of `y = 1/x`, `x ≥ 1`, has volume `π`; its plane section has infinite area | 📏 `MeasureTheory` | `Torricelli.volume_trumpet`, `Torricelli.volume_section_eq_top` |
| `airy_eq_zeros_unbounded_below` | 🏛️ `showcase` | Every solution of `y'' = x y` has zeros unbounded below | 📈 `Analysis` | `Airy.sturm_unbounded_zeros` |
| `glasser_integral` | 🏛️ `showcase` | `∫_{v>0} v^{−1/2} e^{−a/v − bv} dv = √(π/b) e^{−2√(ab)}` for `a ≥ 0`, `b > 0` | 📈 `Analysis` | `Superstatistics.glasser_integral` |
| `prod_two_sin_mul_pi_div` | 🔌 `API` | `∏_{k=1}^{n−1} 2 sin(kπ/n) = n` | 📈 `Analysis` | `SpinRhoLine.prod_two_sin` |
| `splits_of_alternating_sign` | 🔌 `API` | A real polynomial of degree `≤ n` alternating in sign at `n + 1` increasing points splits over `ℝ` | 🧬 `Polynomial` (since 0.2.0; `Analysis` still imports it) | `MSS.realRooted_of_alternating` |
| `pomerance_density_add_dvd_centralBinom` | 🏛️ `showcase` | For `k ≥ 1`, `n + k ∣ C(2n, n)` for a set of `n` of density 1 (Pomerance 2015, Thm 2) | 🧩 `Combinatorics` | `MiddleBinomial.tendsto_density_add_dvd_centralBinom` |
| `rank_fromBlocks_zero₂₁_le_card_add_rank` | 🔌 `API` | `rank [[A, B], [0, D]] ≤ #rows(A) + rank D` over a field | 🔢 `LinearAlgebra` | `Matrix.rank_fromBlocks_zero₂₁_le_right` |
| `cotes_harmonic_mean_polar` | 🏛️ `showcase` | Cotes' harmonic means theorem: the harmonic-mean point of a line's intersections with a plane curve lies on the polar of `p` | 🌀 `AlgebraicGeometry` | `Cotes.harmonic_mean_polar` |
| `card_roots_toFinset_ge_of_alternating_sign` | 🔌 `API` | A nonzero real polynomial alternating in sign at `n + 1` increasing points has at least `n` distinct real roots | 🧬 `Polynomial` | `MSS.card_roots_ge_of_alternating` |
| `splits_of_isRoot_mem_Ioo_of_gaps` | 🔌 `API` | A nonzero real polynomial of degree `≤ n` with a root in each of the `n` gaps of `n + 1` increasing points splits over `ℝ` | 🧬 `Polynomial` | `MSS.realRooted_of_root_per_gap` |
| `sturm_signVariations_sub_eq_card_roots` | 🔌 `API` | Sturm's theorem with Mathlib's `Polynomial.sturmSeq p p'` and `List.signVariations`: the drop of sign variations from `a` to `b` is the number of distinct roots in `(a, b]` (`p` squarefree) | 🧬 `Polynomial` | `Sturm.sturm` |
| `budan_fourier_card_roots_le` | 🔌 `API` | Budan–Fourier: roots in `(a, b]` with multiplicity `≤ V(a) − V(b)` for the derivative tower, with even difference | 🧬 `Polynomial` | `BudanFourier.budan_fourier` |
| `newton_inequality_esymm_roots` | 🔌 `API` | Newton's inequalities `e_k² C(n,k−1) C(n,k+1) ≥ e_{k−1} e_{k+1} C(n,k)²` for the roots of a monic real-rooted polynomial | 🧬 `Polynomial` | `Newton.newton_inequality` |
| `enestrom_kakeya_ne_zero` | 🔌 `API` | Eneström–Kakeya: `∑ a_k z^k` with `a_0 ≥ ⋯ ≥ a_n > 0` has no zero in `‖z‖ < 1` | 📈 `Analysis` | `Dilog.enestrom_kakeya` |
| `matrix_rank_add_le` | 🔌 `API` | `rank (A + B) ≤ rank A + rank B` for matrices over a field | 🔢 `LinearAlgebra` | `Matrix.rank_add_le` |
| `det_mul_eq_sum_det_submatrix_mul_det_submatrix` | 🔌 `API` | Cauchy–Binet: `det (A B) = Σ_{|S| = |m|} det A[:, S] det B[S, :]` | 🔢 `LinearAlgebra` | `Matrix.det_mul_cauchyBinet` |
| `derivative_det_eq_trace_adjugate_mul` | 🔌 `API` | Jacobi's formula `(det A)′ = trace (adj A · A′)` for a matrix of polynomials | 🔢 `LinearAlgebra` | `Matrix.derivative_det` |
| `det_lapMatrix_submatrix_eq_card_spanningTrees` | 🏛️ `showcase` | Kirchhoff's matrix-tree theorem with Mathlib's `lapMatrix`: the reduced Laplacian's determinant counts spanning trees | 🧩 `Combinatorics` | `SimpleGraph.det_reducedLapMatrix_eq_card_spanningTrees` |
| `splits_derivative` 🆕 | 🔌 `API` | If a real polynomial splits over `ℝ`, so does its derivative | 🧬 `Polynomial` | `Newton.RealRooted.derivative` |
| `splits_reverse` 🆕 | 🔌 `API` | If a real polynomial splits over `ℝ`, so does its reverse `Xᵈ p(1/X)` | 🧬 `Polynomial` | `Newton.RealRooted.reverse` |
| `matrix_rank_add_rank_le_rank_fromBlocks` 🆕 | 🔌 `API` | `rank A + rank D ≤ rank [[A, B], [0, D]]` over a field | 🔢 `LinearAlgebra` | `Matrix.rank_add_rank_le_rank_fromBlocks_zero₂₁` |
| `matrix_rank_kronecker` 🆕 | 🔌 `API` | `rank (A ⊗ₖ B) = rank A · rank B` over a field | 🔢 `LinearAlgebra` | `Matrix.rank_kronecker` |
| `adjugate_apply_self_eq_det_principal_submatrix` 🆕 | 🔌 `API` | `adjugate A i i` is the principal minor of `A` without row and column `i` (any finite index type) | 🔢 `LinearAlgebra` | `Matrix.adjugate_apply_self_eq_det_submatrix` |
| `wolstenholme_choose_modEq` 🆕 | 🏛️ `showcase` | Wolstenholme: `C(2p − 1, p − 1) ≡ 1` and `C(2p, p) ≡ 2 (mod p³)` for primes `p ≥ 5` | 🔣 `NumberTheory` | `Wolstenholme.choose_modEq` |
| `rank_fromBlocks_of_isUnit₁₁` 🆕 | 🔌 `API` | rank of a block matrix with invertible corner `= card m + rank` of its Schur complement | 🔢 `LinearAlgebra` | `Matrix.rank_fromBlocks_of_isUnit₁₁` |
| `godsil_gutman` 🆕 | 🏛️ `showcase` | Godsil–Gutman: the average characteristic polynomial over `±1` signings is the matching polynomial | 🧩 `Combinatorics` | `SimpleGraph.godsil_gutman` |
| `bass_determinant_commRing` 🆕 | 🏛️ `showcase` | Bass's determinant formula for the Ihara zeta function over any commutative ring | 🧩 `Combinatorics` | `SimpleGraph.bass_determinant_commRing` |
| `biquadratic_sos_transport` 🆕 | 🔌 `API` | sums of squares of bilinear forms representing `P_H` transport to `P_{Dᵀ H D}` when `Dᵀ D = 1` (signed switching: `D = diag(±1)`) | 🔢 `LinearAlgebra` | `BiquadraticSOS.sos_transport` |
| `int_columns_of_transpose_mul_self` 🆕 | 🔌 `API` | the columns of an integer matrix with `Aᵀ A = 1` are signed unit vectors in distinct rows (`v ⬝ᵥ v = 1` over `ℤ` ⇒ `v = ±eᵢ`) | 🔢 `LinearAlgebra` | `IntOrthonormal.columns_of_transpose_mul_self` |
| `hlawka_generalised` 🆕 | 🏛️ `showcase` | generalised Hlawka inequality: `d₂ + ⋯ + d_{n−1} ≤ (2ⁿ⁻² − 1)(d₁ + d_n)` for `n ≥ 3` vectors of a real inner product space (`n = 3` is Hlawka's) | 📈 `Analysis` | `Hlawka.generalised` |
| `bregman_permanent_le` 🆕 | 🏛️ `showcase` | Brégman: `per A ≤ ∏ᵢ (rᵢ!)^(1/rᵢ)` for an `n × n` `(0,1)`-matrix with row sums `rᵢ` | 🧩 `Combinatorics` | `Bregman.permanent_le` |
| `colorable_iff_forall_finite_induce` 🆕 | 🔌 `API` | de Bruijn–Erdős: a graph is `n`-colourable iff every finite induced subgraph is | 🧩 `Combinatorics` | `SimpleGraph.colorable_iff_forall_finite_induce` |
| `schur_commuting_finrank_le` 🆕 | 🏛️ `showcase` | Schur: a commutative subspace of `M_n(K)` has dimension `≤ ⌊n²/4⌋ + 1` | 🔢 `LinearAlgebra` | `SchurCommuting.finrank_le` |
| `bruck_ryser_chowla` 🆕 | 🏛️ `showcase` | Bruck–Ryser–Chowla: a projective plane of order `n ≡ 1, 2 (mod 4)` forces `n` to be a sum of two squares | 🧩 `Combinatorics` | `BruckRyserChowla.exists_sq_add_sq` |
| `transversalMatroid_indep` 🆕 | 🔌 `API` | the independent sets of the transversal matroid of a finite set family are its partial transversals | 🧩 `Combinatorics` | `Theorems.TransversalMatroid.transversalMatroid_indep` |
| `ded_reciprocity` 🆕 | 🔌 `API` | Dedekind reciprocity: `s(h,k) + s(k,h) = (h² + k² + 1)/(12hk) − 1/4` for coprime `h, k > 0` | 🔣 `NumberTheory` | `DedekindSum.ded_reciprocity` |
| `orientedIncMatrix_mul_transpose` 🆕 | 🔌 `API` | oriented incidence matrix `N`: `N Nᵀ = D − A`, the graph Laplacian, over any ring | 🧩 `Combinatorics` | `SimpleGraph.orientedIncMatrix_mul_transpose` |
| `hua_identity` 🆕 | 🔌 `API` | Hua's identity in a division ring: `a − (a⁻¹ + (b⁻¹ − a)⁻¹)⁻¹ = a b a` for `a, b ≠ 0`, `a b ≠ 1` | 🔢 `LinearAlgebra` | `DGH.hua_classical` |
| `ncard_choose_eq_le_two_mul_log` 🆕 | 🏛️ `showcase` | Singmaster: an integer `a ≥ 2` occurs at most `2 ⌊log₂ a⌋` times in Pascal's triangle | 🧩 `Combinatorics` | `Singmaster.ncard_choose_eq_le_two_mul_log` |
| `sum_card_divisors_mul_totient` 🆕 | 🔌 `API` | Dirichlet identity `τ ∗ φ = σ`: `Σ_{d ∣ n} τ(d) φ(n/d) = σ(n)` | 🔣 `NumberTheory` | `DivisorTotient.sum_card_divisors_mul_totient` |
| `chebyshev_S_docagne` 🆕 | 🔌 `API` | d'Ocagne's identity for the Vieta–Fibonacci polynomials: `S p · S (q−1) − S q · S (p−1) = − S (p−q−1)` | 🧬 `Polynomial` | `Orbit.S_docagne` |
| `zielinski_zych_inequality` 🆕 | 🏛️ `showcase` | Zieliński–Zych: `x^α − π^α/2 + (π^α/2) cos x + α π^(α−1) sin x ≥ 0` for every `α > 0`, `x ≥ 0` (the core of the fractional-moment speed limit) | 📈 `Analysis` | `QSL.zz_inequality_all` |
| `separation_lemma_of_pretransitive` 🆕 | 🔌 `API` | separation lemma: `G` pretransitive on `Ω`, `#A · #B < #Ω` ⇒ some `g` moves `A` off `B` | 🔄 `GroupTheory` | `TotD.separation_lemma_of_pretransitive` |
| `derivative_coe_charpolyRev` 🆕 | 🔌 `API` | Newton's identity for traces: `d/dX (charpolyRev M) = − charpolyRev M · Σₖ trace(Mᵏ⁺¹) Xᵏ` over any commutative ring | 🔢 `LinearAlgebra` | `Matrix.derivative_coe_charpolyRev` |
| `margolus_levitin` | 🏛️ `showcase` | Margolus–Levitin (`ℏ = 1`): if the autocorrelation vanishes at `τ ≥ 0`, then `π ≤ 2 ⟨E⟩ τ` | 📈 `Analysis` | `QSL.margolus_levitin` |
| `praeger_bounded_movement` | 🏛️ `showcase` | Praeger: bounded movement `m` ⇒ `Ω` finite, `≤ 2m − 1` orbits, orbits of size `≤ 3m`, `\|Ω\| ≤ 3m + t − 1` | 🔄 `GroupTheory` | `Praeger.bounded_movement` |
| `schur_commuting_finrank_attained` | 🏛️ `showcase` | Schur's bound is sharp: for `n ≥ 1` a commutative subspace of `M_n(K)` of dimension `⌊n²/4⌋ + 1` exists | 🔢 `LinearAlgebra` | `SchurCommuting.exists_finrank_eq` |
| `reverse_cyclotomic` 🆕 | 🔌 `API` | For `n ≥ 2`, the real cyclotomic polynomial `Φₙ` equals its coefficient reversal | 🔣 `NumberTheory` | `CycloParity.reverse_cyclotomic` |
| `mul_add_mul_eq_trace_smul_add_trace_smul_fin_two` 🆕 | 🔌 `API` | Polarized Cayley–Hamilton identity for two `2 × 2` matrices over a commutative ring | 🔢 `LinearAlgebra` | `Matrix.mul_add_mul_eq_trace_smul_add_trace_smul_fin_two` |
| `mandelstam_tamm_L1` 🆕 | 🏛️ `showcase` | L¹ Mandelstam–Tamm speed limit: vanishing autocorrelation at `τ ≥ 0` implies `1 ≤ D₁ τ` | 📈 `Analysis` | `QSL.mandelstam_tamm_L1` |
| `fanoGroup_card` 🆕 | 🏛️ `showcase` | The group preserving the seven lines of the Fano plane has order `168` | 🔄 `GroupTheory` | `TotD.fanoGroup_card` |
| `resolventSeries_diag_mul_coe_charpolyRev` 🆕 | 🔌 `API` | The diagonal resolvent series times `charpolyRev M` equals `charpolyRev` of the principal submatrix | 🔢 `LinearAlgebra` | `Matrix.resolventSeries_diag_mul_coe_charpolyRev` |
| `variance_mixture_kurtosis_identity` 🆕 | 🔌 `API` | A Gaussian variance mixture has kurtosis `3 E[V²]/E[V]²` and nonnegative excess kurtosis | 📈 `Analysis` | `Superstatistics.variance_mixture_kurtosis_identity'` |
| `exists_fib_modEq_period` 🆕 | 🔌 `API` | Fibonacci numbers have a positive period modulo every positive integer | 🔣 `NumberTheory` | `Pisano.exists_period` |
| `even_of_fib_modEq_period` 🆕 | 🔌 `API` | Every positive Fibonacci period modulo `m > 2` is even | 🔣 `NumberTheory` | `Pisano.even_of_period` |
| `fib_prime_eq_legendreSym` 🆕 | 🔌 `API` | At a prime `p`, `Fₚ ≡ (5/p) (mod p)` | 🔣 `NumberTheory` | `FibLegendre.fib_prime_eq_legendreSym` |
| `flynn_connolly` 🆕 | 🏛️ `showcase` | Infinitely many odd `k` divide `F₁ + ⋯ + Fₖ` | 🔣 `NumberTheory` | `FibonacciSumDivisibility.flynn_connolly` |
| `amiot_interval` 🆕 | 🔌 `API` | A cyclic interval of length `2 ≤ k ≤ n − 2` cannot be preserved by a unit other than `±1` | 🔣 `NumberTheory` | `Segmentos.amiot_interval` |
| `matchingPoly_forest_eq_charpoly` 🆕 | 🔌 `API` | For a forest, the matching polynomial is the characteristic polynomial of its adjacency matrix | 🧩 `Combinatorics` | `SimpleGraph.matchingPoly_forest_eq_charpoly` |
| `matchingPoly_splits` 🆕 | 🔌 `API` | Heilmann–Lieb: the matching polynomial of a finite simple graph splits over ℝ | 🧩 `Combinatorics` | `SimpleGraph.matchingPoly_realRooted` |
| `matchingPoly_root_bound` 🆕 | 🔌 `API` | Heilmann–Lieb: maximum degree at most Δ ≥ 2 bounds the absolute value of each matching root by 2√(Δ−1) | 🧩 `Combinatorics` | `SimpleGraph.matchingPoly_bounded` |
| `godsil_pathTree_identity` 🆕 | 🏛️ `showcase` | Godsil’s path-tree identity compares matching polynomials before and after deleting the starting vertex | 🧩 `Combinatorics` | `SimpleGraph.godsil_identity`, `SimpleGraph.matchingPoly_deleteIncidenceSet_isolate` |
| `matchingPoly_root_power_sum_eq_pathTree_walks` 🆕 | 🏛️ `showcase` | Godsil’s moment theorem: the kth power sum of matching roots counts closed tree-like walks of length k | 🧩 `Combinatorics` | `SimpleGraph.matchingPowerSum_eq_treeLikeWalkCount`, `SimpleGraph.treeLikeWalkCount_eq_sum_pathTree_adjMatrix_pow` |
| `Li₂_add_Li₂_one_sub` 🆕 | 🔌 `API` | Euler reflection: `Li₂(x) + Li₂(1 − x) = π²/6 − log(x) log(1 − x)` for `0 < x < 1` | 📈 `Analysis` | `Dilog.Li₂_add_Li₂_one_sub` |
| `Li₂_landen` 🆕 | 🔌 `API` | Landen: `Li₂(x) + Li₂(x/(x − 1)) = −log²(1 − x)/2` for `0 < x < 1/2` | 📈 `Analysis` | `Dilog.Li₂_landen` |
| `Li₂_sq` 🆕 | 🔌 `API` | Duplication: `Li₂(x²) = 2(Li₂(x) + Li₂(−x))` for `\|x\| ≤ 1` | 📈 `Analysis` | `Dilog.Li₂_sq` |
| `rogersL_fiveterm` 🆕 | 🏛️ `showcase` | Abel’s five-term relation for the Rogers dilogarithm at `x, y ∈ (0, 1)` | 📈 `Analysis` | `Dilog.rogersL_fiveterm` |
| `Li₂c_I` 🆕 | 🏛️ `showcase` | `Li₂(i) = −π²/48 + i G`, with Catalan’s constant `G` | 📈 `Analysis` | `Dilog.Li₂c_I` |
| `matchingPoly_derivative_eq_sum_vertex_deletions` 🆕 | 🔌 `API` | The matching polynomial derivative is the sum of the matching polynomials of the vertex-deleted graphs | 🧩 `Combinatorics` | `SimpleGraph.sum_matchingPoly_deleteIncidenceSet`, `SimpleGraph.matchingPoly_deleteIncidenceSet_isolate` |
| `treeLikeWalkCount_eq_trace_of_lt_egirth` 🆕 | 🔌 `API` | Below the girth, the adjacency trace counts closed tree-like walks | 🧩 `Combinatorics` | `SimpleGraph.treeLikeWalkCount_eq_trace_of_lt_egirth` |
| `trace_hashimoto_pow` 🆕 | 🔌 `API` | Hashimoto matrix power traces count closed non-backtracking walks based at darts | 🧩 `Combinatorics` | `SimpleGraph.trace_hashimoto_pow` |
| `trace_sub_matchingPoly_root_power_sum_eq_trace_hashimoto` 🆕 | 🏛️ `showcase` | Through girth plus one, the adjacency trace minus the matching root power sum equals the Hashimoto trace at positive lengths | 🧩 `Combinatorics` | `SimpleGraph.trace_sub_matchingPowerSum_eq_trace_hashimoto` |
| `ihara_Nk_explicit` 🆕 | 🏛️ `showcase` | The Ihara generating function of the positive Hashimoto traces follows from the differentiated Bass determinant identity | 🧩 `Combinatorics` | `SimpleGraph.ihara_Nk_explicit` |
| `posSemidef_of_charpoly_alternating` | 🔌 `API` | a real symmetric matrix with alternating characteristic polynomial is PSD (corollary of Descartes' rule of signs) | 🔢 `LinearAlgebra` | `AlternatingRoots.posSemidef_of_charpoly_alternating` |
| `psd_quadForm_eq_sum_rank_sq` | 🔌 `API` | the quadratic form of a PSD matrix of rank `k` is a sum of exactly `k` squares of linear forms | 🔢 `LinearAlgebra` | `PosSemidefRankSquares.quadForm_eq_sum_sq` |
| `touchard_bell_add_prime` | 🏛️ `showcase` | Touchard: `B(n + p) ≡ B(n) + B(n + 1) (mod p)` for Bell numbers and every prime `p` | 🔣 `NumberTheory` | `Touchard.bell_add_prime` |
| `polya_redfield_card_mul_sum_orbit_weight` 🆕 | 🏛️ `showcase` | Pólya–Redfield: `\|G\| · Σ_orbits W` is the cycle index at the power sums of the colour weights | 🔄 `GroupTheory` | `PolyaRedfield.card_mul_sum_orbit_weight` |
| `card_biUnion_submodular` 🆕 | 🔌 `API` | `s ↦ \|s.biUnion t\|` is submodular | 🧩 `Combinatorics` | `Finset.card_biUnion_union_add_card_biUnion_inter_le` |
| `card_biUnion_union_inter_eq_of_tight` 🆕 | 🔌 `API` | Under Hall's condition, unions and intersections of tight sets are tight | 🧩 `Combinatorics` | `Finset.card_biUnion_union_eq_card_union`, `Finset.card_biUnion_inter_eq_card_inter` |
| `bondy_exists_erase_injOn` 🆕 | 🏛️ `showcase` | Bondy: from at most `\|X\|` distinct sets some `x ∈ X` can be deleted keeping them distinct | 🧩 `Combinatorics` | `Bondy.exists_erase_injOn` |
| `charpoly_twoLift` 🆕 | 🔌 `API` | Bilu–Linial 2-lifts: `charpoly [[B, C], [C, B]] = charpoly (B + C) · charpoly (B − C)` when `2` is invertible | 🧩 `Combinatorics` | `SimpleGraph.MSS.charpoly_twoLift` |
| `coeff_cyclotomic_mul_mem` 🆕 | 🏛️ `showcase` | Migotti: for distinct primes `p, q`, every coefficient of `Φ_{pq}` is `−1`, `0` or `1` | 🔣 `NumberTheory` | `Migotti.coeff_cyclotomic_mul_mem` |
| `exists_far_from_primes_on_line` 🆕 | 🏛️ `showcase` | Gethner–Wagon–Wick: every line through two Gaussian integers has lattice points arbitrarily far from all Gaussian primes | 🔣 `NumberTheory` | `GaussianMoat.exists_far_from_primes_on_line` |
| `nth_prime_eq` 🆕 | 🏛️ `showcase` | Willans' formula for the `n`-th prime | 🔣 `NumberTheory` | `Willans.nth_prime_eq` |
| `primeCounting_sub_add_one` 🆕 | 🔌 `API` | Legendre's sieve: `π(x) − π(⌊√x⌋) + 1 = Σ_{d ∣ P(⌊√x⌋)} μ(d) ⌊x/d⌋` for `x ≥ 1` | 🔣 `NumberTheory` | `LegendreSieve.primeCounting_sub_add_one` |
| `sum_ceil_le_two_mul_card_edges` 🆕 | 🏛️ `showcase` | Chung–Graham: a graph containing every tree on `n` vertices has `Σ_k ⌈(n − 1)/k⌉ ≤ 2\|E\|` | 🧩 `Combinatorics` | `Panarboreal.sum_ceil_le_two_mul_card_edges` |
| `card_coprime_tuples` 🆕 | 🏛️ `showcase` | Over `𝔽_q`, coprime `m`-tuples of monic polynomials of degrees `n₁, …, n_m ≥ 1` number `q^N − q^(N − m + 1)` | 🔣 `NumberTheory` | `PolynomialCoprimality.card_coprime_tuples` |
| `line_inter_iff` 🆕 | 🏛️ `showcase` | McMullin: the line through the inflection points of a real quartic meets it again at `φa − b/φ` and `φb − a/φ` | 📈 `Analysis` | `McMullin.line_inter_iff` |
| `mandelstam_tamm_weak` 🆕 | 🏛️ `showcase` | Textbook Mandelstam–Tamm (`ℏ = 1`): vanishing autocorrelation at `τ ≥ 0` implies `1 ≤ ΔE · τ` | 📈 `Analysis` | `QSL.mandelstam_tamm_weak` |
| `kemeny_exists_const` 🆕 | 🏛️ `showcase` | Kemeny's constant: `Σ_t π_t m_st` does not depend on the start `s` (proof via Kac's formula) | 🔢 `LinearAlgebra` | `Kemeny.exists_const` |
| `lame_fib_euclidSteps_le` 🆕 | 🏛️ `showcase` | Lamé: `n` steps of Euclid's algorithm on `(x, y)` give `F_{n+1} ≤ y`, so `n ≤ 5 ·` (digits of `y`) | 🔣 `NumberTheory` | `Lame.fib_euclidSteps_le` |
| `pappus_guldin_volume_revolution` 🆕 | 🏛️ `showcase` | Pappus–Guldin: revolving a measurable region `R` gives volume `2π ∫_R r` | 📏 `MeasureTheory` | `PappusGuldin.volume_revolution` |
| `fejer_jackson_sum_pos` 🆕 | 🏛️ `showcase` | Fejér–Jackson: `Σ_{k=1}^{M} sin(kθ)/k > 0` on `(0, π)` | 📈 `Analysis` | `Dilog.fejerSum_pos` |
| `tripartite_exists_triangle_of_mul_add` 🆕 | 🏛️ `showcase` | Bondy–Shen–Thomassé–Thomassen: densities with `αβ + γ > 1` (and cyclically) force a triangle across `A, B, C` | 🧩 `Combinatorics` | `TripartiteTuran.exists_triangle_of_mul_add` |
| `ibis_tfae` 🆕 | 🏛️ `showcase` | Cameron–Fon-Der-Flaass IBIS: equal base lengths ⟺ re-ordering invariance ⟺ matroid bases | 🔄 `GroupTheory` | `IBIS.tfae` |
| `chan_exists_blue` 🆕 | 🏛️ `showcase` | Melody Chan: a two-colouring of `Fⁿ` preserved by no invertible matrix but the identity (`\|F\| > n + 1` or `F` infinite) | 🔄 `GroupTheory` | `Chan.exists_blue` |
| `neumann_separation_lemma` 🆕 | 🔌 `API` | P. M. Neumann: if the points of a finite `A` have infinite orbits, some `g` gives `(g • A) ∩ B = ∅` for finite `B` | 🔄 `GroupTheory` | `TotD.neumann_separation_lemma` |
| `hexachord_icv_compl` 🆕 | 🏛️ `showcase` | Generalised hexachord theorem over `ℤ_n`, with signs and for every `n` | 🧩 `Combinatorics` | `Hexachord.icv_compl` |
| `wielandt_centralizing_fixedPoint_eq_one` 🆕 | 🔌 `API` | Wielandt: a permutation commuting with a transitive action and fixing a point is the identity | 🔄 `GroupTheory` | `MusicTheory.Duality.centralizing_fixedPoint_eq_one` |
| `collatz_wielandt_abs_le` 🆕 | 🔌 `API` | Collatz–Wielandt: `A ≥ 0`, `w > 0`, `A w ≤ B w` give `\|μ\| ≤ B` for every real eigenvalue | 🔢 `LinearAlgebra` | `SimpleGraph.collatzWielandt` |
| `catalan_prime_zmod` 🆕 | 🔌 `API` | `Catalan(p) ≡ 2 (mod p)` for every prime `p` | 🔣 `NumberTheory` | `PrimeCongruences.catalan_prime` |
| `gap_le_two_mul_genus_sub_one` 🆕 | 🔌 `API` | Every gap of a numerical semigroup is at most `2g − 1` (`g` the genus) | 🔣 `NumberTheory` | `P3b.gap_le_two_mul_genus_sub_one` |
| `bailey_quasiComplete_iff` 🆕 | 🏛️ `showcase` | Bailey: a Cayley table is quasi-complete iff the two orderings are terraces | 🧩 `Combinatorics` | `Bailey.quasiComplete_iff` |
| `local_maxima_sum_card_windowMax` 🆕 | 🏛️ `showcase` | Austin–Fagen–Lehrer–Penney: a random permutation has on average `(2n − k + 1)/(k + 1)` `k`-local maxima | 🧩 `Combinatorics` | `LocalMaxima.sum_card_windowMax` |
| `esymm_geometric_eq_gaussBinom` 🆕 | 🔌 `API` | `e_k(1, X, …, X^{n−1}) = X^{k(k−1)/2} [n k]_X` | 🧩 `Combinatorics` | `GaussBinom.esymm_geometric` |
| `biquadratic_sos_iff_psd_gram` 🆕 | 🔌 `API` | a real biquadratic form is a sum of at most `r` squares of bilinear forms iff it has a PSD Gram matrix of rank at most `r` | 🔢 `LinearAlgebra` | `WeightedGramSOS.lengthAtMost_iff_gram`, `WeightedGramSOS.gram_to_sos`, `WeightedGramSOS.sos_to_gram` |
| `posSemidef_rank_iff_of_proportional_columns` 🆕 | 🔌 `API` | with column `none` = `l` · column `some u`, a Hermitian matrix is PSD iff it is after deleting row and column `none`, with the same rank | 🔢 `LinearAlgebra` | `WeightedFixedPair.deletion_preserves` |

## 🗂️ Contents

| Area | File | Main result |
|---|---|---|
| `Algebra.Ring` | `Continuant` | Euler's continuant; `a⁻¹ + r + b⁻¹ = a⁻¹ K(a,r,b) b⁻¹` |
| `AlgebraicGeometry.SegrePersistence` | `SegreBSR` 🆕 | Upper bound of qp(P^{m−1} × P^3) ≤ ⌈4m/3⌉: Descartes independence of the points b_i = (1, i, i³) and of the b_i ⊗ b_i, vanishing of the coefficients in one group and between groups; for the note «Quadratic persistence of Segre varieties and a linear gap between biquadratic SOS rank and Zarankiewicz bounds» ([doi:10.5281/zenodo.24036320](https://doi.org/10.5281/zenodo.24036320)); 🦉 Theorem 1, the gap arithmetic and the upper bound BSR ≤ mn − max(m,n) + 1 in Isabelle (`Isabelle/SegrePersistence`, `Isabelle/BSRRational`) |
| | `PluckerLower` 🆕 | Lower bound of the same theorem for points in general position: a nonzero M with M a_i ∈ ⟨b_i⟩ when 3k < 4m, M has rank 4, and the pulled-back Plücker form is a nonzero symmetric form vanishing on simple tensors with every a_i ⊗ b_i in its radical |
| | `BlockBound` 🆕 | Core of the block bound qp ≤ n⌈m/3⌉ (Theorem 3 of the note): propagation along the cyclic graph on ℤ/n kills every unknown of the mixed component; coefficient extraction over the n-th roots of unity; the internal 3 × 3 component vanishes |
| | `XCQFamily` 🆕 | Above the length-eight form Q of Xu–Cui–Qi (arXiv:2602.21570, Thm 4.1): `F_t = Q + t(x₂y₁ + x₃y₂ + x₄y₃)²`, whose nine-square Gram matrix is extreme of rank nine, is nevertheless a sum of eight squares for every `t ≥ 1/2` and of seven at `t = 1/2` |
| | `GramUnique` 🆕 | Uniqueness of the PSD Gram matrix vanishing at points where the radical map is injective; the Gram matrix of Σ c_j u_j² is PSD, kills the points and has rank e (Theorem 6 of the note) |
| `AlgebraicGeometry.PlaneCurve` | `Cotes` 🆕 | Cotes' harmonic means theorem: the harmonic-mean point of the `d` intersections of a line through `p` with a plane curve lies on the polar of `p`. |
| `Analysis.InnerProductSpace` | `Hlawka` 🆕 | Hlawka's inequality and Djoković's generalisation `d_2 + ⋯ + d_{n-1} ≤ (2^(n-2) - 1)(d_1 + d_n)` in real inner product spaces. |
| `Analysis.ODE.RungeKutta` | `OrderConditions` 🆕 | Butcher order conditions `γ(t) Φ(t) = 1` over planar rooted trees, reduced to a finite catalogue; Euler, Heun, RK4 (order 4, not 5), Dormand–Prince (order 5), Gauss–Legendre `s = 3` (order 4 in `ℚ(√15)`; order 6 in the denominator-cleared form over `ℤ[√15]` by `decide`); `Φ` invariant under permuting children |
| | `GaussLegendreOrder` 🆕 | Gauss–Legendre `s = 3` has order exactly 6: the bushy tree with 6 leaves fails, in `ℚ(√15)` and in the denominator-cleared form |
| `Analysis.Polynomial` | `EnestromKakeya` 🆕 | Eneström–Kakeya: positive non-increasing coefficients give no zero in the open unit disk; zeros on the circle are roots of unity; strictly decreasing coefficients give none in the closed disk |
| | `McMullin` 🆕 | Lin McMullin's theorem: the line through the two inflection points of a real quartic meets it again at `φa − b/φ` and `φb − a/φ`; the gaps are in the golden ratio. |
| `Analysis.Polynomial.RealRoots` | `RealRooted` 🆕 | Real-rooted polynomials (`Splits` over `ℝ`): closure, root count; sign alternation at `n + 1` points gives `n` roots; one root per gap of an increasing sequence gives real-rootedness; combinations of interlacing pairs |
| | `Sturm` 🆕 | Sturm's theorem: for squarefree `p`, the number of distinct roots in `(a, b]` is `V(a) − V(b)` for the Sturm sequence; the chain agrees with Mathlib's `Polynomial.sturmSeq`, and `V` is `List.signVariations` of the values |
| | `BudanFourier` 🆕 | Budan–Fourier: the number of roots in `(a, b]` with multiplicity is at most the drop of sign variations of `p, p′, p″, …`, with even difference |
| | `VirtualRoots.Basic` 🆕 | Virtual roots (González-Vega–Lombardi–Mahé): a degree-`d` polynomial has `d` of them, sorted, and they interlace with those of `p′` (Coste et al., Prop. 2.3) |
| | `VirtualRoots.Count` 🆕 | The number of virtual roots in `(a, b]` equals the Budan–Fourier drop `V(a) − V(b)` |
| | `Descartes` 🆕 | The Budan–Fourier count at `0` is Mathlib's `Polynomial.signVariations` |
| | `NewtonInequalities` 🆕 | Newton's inequalities `e_k² C(n,k−1) C(n,k+1) ≥ e_{k−1} e_{k+1} C(n,k)²` for real-rooted polynomials; log-concavity of the normalized means; real-rootedness survives `derivative` and `reverse` |
| | `AlternatingRoots` 🆕 | Alternating coefficients of a monic real polynomial force all roots >= 0; real symmetric matrices with alternating charpoly are PSD (`AlternatingRoots.root_nonneg_of_alternating`, `AlternatingRoots.posSemidef_of_charpoly_alternating`). |
| | `IsolationCount` 🆕 | Roots of a real polynomial isolated by `d` ordered sign-change intervals: one simple root per interval; count above a threshold (`IsolationCount.isolation_roots`, `IsolationCount.isolation_count_above`, `IsolationCount.isolation_count_above_nb`). |
| `Analysis.Semigroup` | `ChernoffBound` 🆕 | Chernoff's estimate `‖exp(n(Q − 1))x − Qⁿx‖ ≤ √n ‖Qx − x‖` for a linear contraction `Q` of a real Banach space (classical; the product formula is not in this file) |
| `Analysis.SpecialFunctions.Airy` | `PowerSeries` 🆕 | The Airy recurrence `c_{k+3} = c_k/((k+2)(k+3))` gives `y'' = X y` in `ℚ⟦X⟧` |
| | `Basic` 🆕 | The real Airy functions are entire and solve `y'' = x y`; zeros unbounded below (Sturm comparison from Rolle and the IVT); dominant solutions do not decay; a recessive solution by reduction of order and an entire one; infinitely many quantum-bouncer levels |
| | `Perturbation` 🆕 | `w = u²` for `u'' = (x − E) u` satisfies `w''' = 4 (x − E) w' + 2 w` |
| `Analysis.SpecialFunctions.Dilogarithm` | `Basic` 🆕 | The real dilogarithm `Li₂`: `Li₂ 1 = π²/6`, derivative, Euler's reflection, Landen's identity, duplication, values at `φ⁻²`, `φ⁻¹`, `−φ⁻¹`; the Rogers dilogarithm, `L(φ⁻²) = π²/15` |
| | `Clausen` 🆕 | The Clausen function `Cl₂` and Catalan's constant `G = Cl₂(π/2)`; the Bernoulli parabola `∑ cos(nθ)/n²`; `Cl₂ > 0` on `(0, π)`; the two series never vanish together on `(0, 2π)` |
| | `ComplexBoundary` 🆕 | The complex dilogarithm on the closed disk: boundary values `π²B₂(x) + i Cl₂(2πx)`, no zero on the circle, derivatives of the branches `Li₂ + 4π²A + 2πiB log`; a zero of the imaginary part inside the disk (O'Sullivan) |
| | `FiveTerm` 🆕 | Abel's five-term relation for the Rogers dilogarithm, with `L(1/2) = π²/12` and `L(1/4) + 2 L(1/3) = π²/6` |
| | `CircleFloor` 🆕 | The dilogarithm stays away from zero on the unit circle |
| `Analysis.SpecialFunctions.Integrals` | `LogDivSelf` 🆕 | `∫₁ᴺ log x / x dx = (log N)² / 2` |
| `Analysis.SpecialFunctions.Polylog` | `HausdorffFloor` 🆕 | The antipodal floor of Hausdorff-moment power series on the unit circle; \|Li_s z\| ≥ η(s) for real s > 0, attained at z = −1; 🦉 also in Isabelle (`Isabelle/AFP/Polylog_Antipodal_Floor`, submitted to the AFP) |
| | `AntipodalCounterexamples` 🆕 | Exact examples: three times monotone, or log-convex and convex, coefficients need not have their minimum on the unit circle at z = −1; 🦉 also in Isabelle (`Isabelle/AFP/Polylog_Antipodal_Floor`, submitted to the AFP) |
| `Analysis.SpecialFunctions.Trigonometric` | `FejerJackson` 🆕 | The Fejér–Jackson inequality `∑_{k=1}^M sin(kθ)/k > 0` on `(0, π)` |
| `Analysis.TransformerAttention` | `CriticalExponents` 🆕 | Phase A exponents of the attention decay: `2η² + ηγ_χ + 1 = 0`, `βχ = −1`, `α + χ = 2`, Rushbrooke and Josephson with `d = 1`, the Fisher residual, `η = 2γ` refuted on `(0, 1)`, AM-GM bound `γ_χ ≥ 2√2` |
| | `CardyPDI` 🆕 | `log PDI + ΔH_Cardy = 0` (Phase 7 form), residual `−log 2 / 2` (Phase 8 form); `d/dx artanh x = 1/(1 − x²)` |
| | `Pade` 🆕 | The `[2/2]` minus the `[1/1]` Padé approximant of `e^{−z}` is `2z³/((z + 2)(z² + 6z + 12))`; `θ_eff` closed form |
| | `CayleyMap` 🆕 | Fixed point `z* = (√17 − 3)/2` of `(2 − z)/(2 + z)`, `χ = (5 + √17)/4`, Floquet multiplier `(√17 − 9)/8` with `|μ| < 1` |
| | `RGFlow` 🆕 | `V = γ − γ³/3` gives `−V' ≠ β = −(1 − γ²)/2` (factor 2); the corrected `V = γ/2 − γ³/6`; `tanh(t/2 + c)` solves `γ' = (1 − γ²)/2` |
| | `GammaMobius` 🆕 | The Padé exponent `(2θ − T√2)/(2θ + T√2)` is the Möbius transform `(1 − u)/(1 + u)` of `u = T/(θ√2)` (needs `s² = 2`); the horizon `θ√2 (1 − γ)/(1 + γ)` at the Padé exponent equals `T`; `β = −2u/(1 + u)²` |
| | `HeatCapacity` 🆕 | Erratum to the Hagedorn heat capacity: both derivations give `(log N)²/12`, three times smaller than the published `(log N)²/4` |
| | `ResidualJacobian` 🆕 | The Jacobian of a residual stream `h ↦ h + w(h)` is the ordered product of the layer Jacobians `I + w′` along the trajectory |
| | `EntropyBound` 🆕 | Entropy of a distribution on N points is at most log N, with equality iff uniform (area law, part i). |
| | `MaxEnt` 🆕 | Part I, Thm 6.2 (corrected): the MaxEnt distribution under `E[log d] = λ` is the power law, with a unique `γ > 0` iff `0 < λ < log(N!)/N`. |
| `Combinatorics.Additive` | `AddClosedInterval` 🆕 | An additively closed `S ⊆ ℕ` containing `[a, 2a]` contains `[a, ∞)` |
| | `DissociatedGreedy` 🆕 | Erdős Problem 963: every set of `n` reals has a dissociated subset of size `Nat.log 3 n` (greedy bound, Erdős 1965; closes `erdos_963.variants.greedy` of formal-conjectures). |
| `Combinatorics.Caballero` | `AngularPeaks` 🆕 | Exact peaks of the angular ambiguity profile for Dyck words of divisors, a = 2: (b+3)/(3b+4) at slope 2/3 and (3b+1)/(3b+2) at slope 1/3, conditional on the classification of Part I (`CaballeroPeaks.pico_dos_tercios_condicional`, `CaballeroPeaks.pico_un_tercio_condicional`). |
| | `AngularExact` 🆕 | Part III: algebraic bridge from the three-step law and three representative sections to the finite-`b` profile; `CaballeroExact.control_peak_values`. |
| | `AngularPhaseFiber` 🆕 | Part III: the phases in `[0,1)` producing a prescribed floor quintuple form an interval whose Lebesgue measure is its width (`CaballeroPhaseFiber.volume_phase_fiber`). |
| | `AngularListStability` 🆕 | Part III: stability of the classification list under the three-unit translation (`CaballeroListStability.estabilidad`). |
| | `AngularStepPartition` 🆕 | Part III: the two sections split exactly into consecutive intervals and the four regions translate invertibly (`CaballeroStepPartition.region_translation`). |
| | `AngularSectionTransport` 🆕 | Part III: transport of words between the old and new sections (`CaballeroSectionTransport.region_word`). |
| | `AngularGapPatterns` 🆕 | Part III: gap patterns of the phase fibers (`CaballeroGapPatterns.gap_iff`). |
| | `AngularPhaseTable` 🆕 | Part III: piecewise-affine table of the phase functions and their continuity (`CaballeroPhaseTable.fases_continuas`). |
| | `AngularPhaseMass` 🆕 | Part III: measure of each gap piece and the phase sum (`CaballeroPhaseMass.gap_length`, `CaballeroPhaseMass.phase_sum`). |
| | `AngularThreeStep` 🆕 | Part III, Theorem A: the three-step law for the ambiguous section length, conditional on the classification of Part I (`CaballeroExact.three_step`). |
| | `AngularPhase2` 🆕 | Part III: phase-2 profile; `F2` integrates to `5/18` and the uniform length formula (`CaballeroFase2.integral_F2`, `CaballeroFase2.longitud_uniforme`). |
| | `AngularPhaseLemma` 🆕 | Part III: the phase functions have exactly the stated breakpoints (`CaballeroPhaseLemma.phases`). |
| | `AngularPaper3Final` 🆕 | Part III, Theorem B: exact finite-`b` profile, uniform profile and mean, conditional on the classification of Part I (`CaballeroPaper3Final.exact_profile_final`, `CaballeroPaper3Final.perfil_uniforme_final`, `CaballeroPaper3Final.media_perfil_final`). |
| | `AngularDiagonal` 🆕 | Part III, diagonal theorem: for b >= 3 no cell of the section theta = 1 is ambiguous and the ambiguous length vanishes exactly, conditional on the classification of Part I (`CaballeroDiagonal.diagonal_completa`). |
| | `AngularGeneralA` 🆕 | Part IV, Lemma 7: for realisable cell vectors the row multiset Z^r and the column multiset Z determine each other, for every a (`CaballeroGeneralA.rows_iff`); base definitions of Part IV. |
| | `AngularSlopeTwo` 🆕 | Caballero Part IV, Lemma 15: the positive rows of a slope-2/q vector are Phi(T - v), v in Sigma, v <= T. |
| | `AngularWindows` 🆕 | Part IV, Lemma 9: the window sums S_k, 0 <= k <= a, determine a floor form (`CaballeroWindows.windowSums_determine_floorVec`). |
| | `AngularTwoStep` 🆕 | Part IV, Lemma 16: row multiset of the two-step vector (x, b-rho, b, ..., b) and its realisation for Delta >= 2 rho - 1 (`CaballeroTwoStep.lem_twostep`). |
| | `AngularUpperTail` 🆕 | Part IV, Lemma 8 (upper tail): for non-decreasing vectors with entries in [-1,b], spread at most E and v_a <= b - E, equal row multisets Z^r give equal window sums (`CaballeroGeneralA.upper_tail`). |
| | `AngularBlock` 🆕 | Part IV, Lemma 11: at a central point and 0 < theta < 1/a the increments delta(k) of the closing-bracket counts are m-periodic with delta_i = c_{a-i} - c_{-i-1}, m J <= z_0 <= m (J+1), and all delta_i = 1 iff c = O_1(s) (`CaballeroBlock.block_structure`). |
| | `AngularBand` 🆕 | Part IV, Lemma 13: for central cells and every k >= z_0 the window count D(k) stays within a+1 of z_0, and a+1 is sharp (`CaballeroGeneralA.band_le`, `band_sharp`). |
| | `AngularK6Even` 🆕 | Part IV, Theorem 17 (a even): the two-step vector and the slope-2/q vector are distinct realisable cell vectors with the same Z (`CaballeroK6Even.k6_even`); the second peak of the ambiguity profile. |
| | `AngularSecondPeakOdd` 🆕 | Part IV, Theorem 18: for odd a the second peak has a family of ambiguous cells, a two-step vector and a slope-2/q vector with the same Z (`CaballeroK6Odd.thm_K6odd`). |
| | `AngularMarker` 🆕 | Part IV, Lemma 12: at a central point and 0 < theta <= 1/a, unless c = O_1(s), exactly one of delta_0, ..., delta_a is at least 2 (`CaballeroMarker.exactly_one_marker`). |
| | `AngularWidths` 🆕 | Part IV, Lemma 4: widths of the primary floor patterns and the three-piece formula of the primary phase function U_a on (0, 1/a], for every a >= 2 (`CaballeroWidths.phaseWidth_pattern_mid`). |
| | `AngularCentralInjective` 🆕 | Part IV, Theorem 2 (central injectivity): a realisable cell with entries in [-1, b-E] and spread at most E is the only such cell of its fibre among realisable cells with entries in [-1, b-1] and spread at most E (`CaballeroCentralInjective.central_injectivity`). |
| | `AngularLowerBound` 🆕 | Part IV, Theorem 5: the lower bound L_b(theta) >= b U_a(theta) for every theta > 0, a >= 2, b >= 1, and liminf_b A_{a,b}(theta) >= U_a(theta) (`CaballeroLowerBound.lower_bound`). |
| | `AngularFirstPeak` 🆕 | Part IV, Corollary 6: for a >= 2, the ambiguous proportion at theta = 1/(a+1) tends to 1 as b tends to infinity (`CaballeroFirstPeak.tendsto_ambProportion_first_peak`). |
| | `AngularSecondPeakLiminf` 🆕 | Part IV, Theorem 3: second-peak lower bounds liminf_b A_{a,b}(2/(a+1)) >= 1/(a+1) (a even) and liminf_b A_{a,b}(2/(a+2)) >= 2/((a+1)(a+2)) (a odd) (`CaballeroSecondPeak.thm_K6`). |
| | `AngularRigid` 🆕 | Part IV, Proposition 14: for 0 < theta <= 1/a a central cell of the section that is not of the form O_1(s) has a singleton fibre (`CaballeroRigid.central_rigidity`). |
| | `AngularPrimaryPhase` 🆕 | Part IV, Theorem 1: for a >= 2 and 0 < theta <= 1/a, 0 <= L_b(theta) - b U_a(theta) <= 24a^2+74a+59; the ambiguous proportion tends to U_a(theta) uniformly with rate O_a(1/b), with U_a given by three explicit formulas (`CaballeroPrimaryPhase.primary_phase`). |
| | `AngularRate` 🆕 | Part IV, Theorem 1 (rate): for a >= 2, 0 < theta <= 1/a and b >= 1, A_{a,b}(theta) - U_a(theta) lies in [-1/b, (12a+11)/b] (`CaballeroRate.ambProportion_sub_primaryPhase_mem`). |
| | `AngularTent` 🆕 | Part IV, after Theorem 5: the limit profile equals the tent 1 - a(a+1)\|theta - 1/(a+1)\| of Part II on [1/(a+2), 1/a] and exceeds it on (0, 1/(a+2)) (`CaballeroTent.profile_vs_tent`). |
| | `AngularStripCells` 🆕 | Part IV, Section 4: on the first strip every coordinate of a cell lies in {J-1, J, J+1}, and c_h = J + floor(u + h theta) when J <= b-1 (`CaballeroStripCells.strip_cell`). |
| | `AngularK6Remark` 🆕 | Part IV, Remark after Theorem 3: where g reaches b (g_a = b iff Delta <= 3a, resp. T <= 4a-1), c = g for a = 2, x = b-2, b-1, and the symmetric semigroup <2, q> behind Theorem 17 (`CaballeroK6Remark.removed_indices`). |
| | `AngularK6Examples` 🆕 | Part IV, examples: for a = 4, x = 0, b >= 32 the vector g of Theorem 17 satisfies the hypotheses of Theorem 2 with E = 4, and the a = 4 examples of the text (`CaballeroK6Examples.g_centralE`). |
| `Combinatorics.Choose` | `Singmaster` 🆕 | Singmaster's bound: `a ≥ 2` occurs at most `2 ⌊log₂ a⌋` times in Pascal's triangle (Singmaster states `2 + 2 ⌊log₂ a⌋`). |
| | `MiddleBinomialDivisors` 🆕 | Pomerance (Monthly 2015): for `k ≠ 1`, `n + k ∤ C(2n, n)` for infinitely many `n`; `v_p(n + k) ≤ v_p(C(2n, n))` for primes `p ≥ 2k`; `pq ∣ C(2n, n)` for `n = pq + k`, `k < p`, `3p/2 < q < 2p`. |
| | `MiddleBinomialDensity` 🆕 | Pomerance (Monthly 2015), Theorem 2: for `k ≥ 1`, `n + k ∣ C(2n, n)` for a set of `n` of asymptotic density 1 (counting base-`p` digits `≥ p/2` for the primes `p < 2k`). |
| `Combinatorics.Configuration` | `BruckRyserChowla` 🆕 | Bruck–Ryser–Chowla: a projective plane of order `n ≡ 1, 2 (mod 4)` forces `n` to be a sum of two squares (no planes of order 6, 14). |
| `Combinatorics.Enumerative` | `Touchard` 🆕 | Touchard's congruence `B(n + p) ≡ B(n) + B(n + 1) (mod p)` for Bell numbers (umbral calculus in `(ZMod p)[X]`). |
| | `PrimeCongruences` 🆕 | Congruences at primes: `C(2p, p) ≡ 2`, `Catalan(p) ≡ 2`, `D(p) ≡ -1 (mod p)`. |
| | `LocalMaxima` 🆕 | Mean number of `k`-local maxima of a random permutation: `(2n − k + 1)/(k + 1)` (Austin–Fagen–Lehrer–Penney). |
| `Combinatorics.Frieze` | `IntegerDominance` 🆕 | Two integer Conway–Coxeter friezes of width 11 whose middle rows are strictly ordered (no sign change; Tabachnikov's Problem 1, 2018) |
| | `TwoSignChanges` 🆕 | Two integer Conway–Coxeter friezes of width 12 whose rows 6 = ⌊w/2⌋ differ with no zero and exactly two cyclic sign changes |
| `Combinatorics.Hall` | `Tight` 🆕 | The neighbourhood function of a set system is submodular; under Hall's condition tight sets are closed under union and intersection |
| `Combinatorics.LatinSquare` | `Terrace` 🆕 | Bailey: the Cayley table `L(a, b)` of a finite group is a quasi-complete Latin square iff `a⁻¹` and `b` are terraces. |
| `Combinatorics.Matroid` | `Transversal` 🆕 | Partial transversals of a finite set system are the independent sets of a matroid (augmentation through Hall's theorem and tight sets) |
| | `TransversalObstruction` 🆕 | The largest tight subset of a partial transversal decides every insertion and describes the matroid closure |
| `Combinatorics.Multigraph` | `SpanningTrees` 🆕 | Spanning trees of finite multigraphs: parallel copy, subdivision, contraction and gluing at a vertex; `τ(G₁ ∪ᵥ G₂) = τ(G₁) τ(G₂)` |
| | `ExtremalRules` 🆕 | For multigraphs with `m` edges: `T(m+1) > T(m)`; a cut vertex is never extremal; a vertex of degree two gives `τ ≤ T(m-1) + T(m-2)`; an extremizer with `m ≥ 4` has no triple edge |
| | `SkeletonBounds` 🆕 | Matrix-tree theorem for weighted multigraphs, `τ(G) ≤ (2m/(n-1))^(n-1)/n`, and the two bounds for the multigraphs on a fixed skeleton |
| `Combinatorics.Permanent` | `Bregman` 🆕 | Brégman's theorem: a `(0,1)`-matrix with non-zero row sums `rᵢ` has `per A ≤ ∏ᵢ (rᵢ!)^(1/rᵢ)` (Schrijver's proof). |
| `Combinatorics.SetFamily` | `Bondy` 🆕 | Bondy's theorem: at most `\|X\|` distinct sets stay distinct after deleting some `x ∈ X` (rank argument over `ZMod 2`). |
| `Combinatorics.SimpleGraph` | `OrientedIncMatrix` 🆕 | The oriented incidence matrix `N` and the Gram factorization `N Nᵀ = D − A` |
| | `TripartiteTuran` 🆕 | Tripartite Turán theorem (Bondy–Shen–Thomassé–Thomassen): densities `αβ + γ > 1` (cyclically), e.g. all `> 1/φ`, force a triangle across the parts. |
| | `Panarboreal` 🆕 | Panarboreal lower bound: a graph containing every tree on `n` vertices has `2\|E\| ≥ Σ_k ⌈(n − 1)/k⌉` (Chung–Graham); the constant of `s(n) ~ c n log n` is open. |
| | `JohnsonBound` 🆕 | Erdős Problem 835: the Johnson bound α(J(n, k)) ≤ johnsonBound n 4 k for the independence number of the Johnson graph (Johnson 1962; closes `indepNum_johnson_le_johnsonBound` of formal-conjectures). |
| `Combinatorics.SimpleGraph.Coloring` | `DeBruijnErdos` 🆕 | De Bruijn–Erdős: a graph is `n`-colorable iff all its finite induced subgraphs are |
| `Combinatorics.SimpleGraph.Ihara` | `Bass` 🆕 | Bass's formula `(1 − u²)^|V| det(1 − uB) = (1 − u²)^|E| det(1 − uA + u²(D − 1))` for the non-backtracking operator `B` |
| | `TraceFormula` 🆕 | `tr(Aᵏ)` counts closed walks; Bass's formula in `R[X]` and its derivative; the generating function of `tr(Bᵏ)` from `A` and `D` |
| | `NbWalkCount` 🆕 | `B` is the `0-1` matrix of the non-backtracking relation; `tr(Bᵏ)` counts closed non-backtracking dart sequences |
| | `NbVanishing` 🆕 | `tr(Bᵏ) = 0` for `0 < k <` girth |
| | `PathTreeLift` 🆕 | Tree-like closed walks (lifts to Godsil's path tree); acyclic edge support implies tree-like |
| | `TreeLikeWalks` 🆕 | Tree-like walk counts, matching power sums `p_k`; below the girth every closed walk is tree-like |
| | `PowerSumGenfun` 🆕 | The power-sum generating function of a multiset is a sum of geometric series |
| | `PowerSumLogDeriv` 🆕 | Power sums times `∏(1 − θX)` give the reverse of the derivative |
| | `ResolventDiag` 🆕 | `(∑ (Mᵏ)ᵢᵢ Xᵏ) · charpolyRev M = charpolyRev (M∖i)` |
| | `GodsilMoment` 🆕 | `∑_v μ(G − v) = X μ′(G)` |
| | `MomentBridge` 🆕 | Closed tree-like walks at `v` ↔ closed walks at the root of `T(G, v)`; Godsil's identity in charpoly form |
| | `MomentAssembly` 🆕 | Godsil's moment theorem: `p_k` = number of closed tree-like walks of length `k` |
| | `GapWindow` 🆕 | The gap law `tr(Aᵏ) − p_k = tr(Bᵏ)` for `1 ≤ k ≤ girth + 1` |
| | `BassCommRing` 🆕 | Bass's determinant formula over every commutative ring, by descent to `ℤ[X]` and evaluation. |
| `Combinatorics.SimpleGraph.MatrixTree` | `Basic` 🆕 | Reduced Laplacian `L₀ = N₀ N₀ᵀ`; `det L₀` as a sum of squared maximal minors (Cauchy–Binet) |
| | `SpanningTreeMinor` 🆕 | A squared maximal minor of `N₀` is `1` iff its edges span a connected subgraph, else `0` |
| | `Kirchhoff` 🆕 | Kirchhoff's matrix-tree theorem: `det L₀` = number of spanning trees, over any integral domain; 🦉 also in Isabelle (`Isabelle/AFP/Kirchhoff_Matrix_Tree`) |
| `Combinatorics.SimpleGraph.MatchingPolynomial` | `Basic` 🆕 | The matching polynomial `μ(G) = ∑ (−1)^k m_k X^(n−2k)`: monic of degree `n`, isomorphism invariant, vertex-deletion recurrences for `m_k`, the partition function and `μ` |
| | `RamanujanBound` 🆕 | The bound `2√(k−1)` and the Ramanujan predicate; `2√(k−1) ≤ k` |
| | `Signing` 🆕 | Signed adjacency matrices |
| | `ExpectedCharpoly` 🆕 | `±1` edge signings and the statement of the Godsil–Gutman identity |
| | `GodsilGutman` 🆕 | Godsil–Gutman: the characteristic polynomials of all `±1` signings sum to `#signings • μ(G)`; matchings ↔ edge involutions |
| | `TwoLift` 🆕 | `charpoly [[B, C], [C, B]] = charpoly (B + C) · charpoly (B − C)` (2-lifts) |
| | `PathTree` 🆕 | Godsil's path tree `T(G, u)` is acyclic; prepending the root edge |
| | `MatchingSum` 🆕 | `μ` is multiplicative on disjoint unions, binary and indexed; the recurrence with the vertex removed |
| | `Divisibility` 🆕 | `T(G, u)` minus its root is the union of the `T(G − u, b)`; Godsil's identity `μ(G) μ(T − r) = μ(G − u) μ(T)` |
| | `ForestComponents` 🆕 | `μ(G) = ∏ μ(components)`; `μ(G) ∣ μ(T(G, u))` for connected `G` |
| | `ForestRealRooted` 🆕 | `μ(forest) = charpoly(A)`; Heilmann–Lieb: `μ(G)` is real-rooted for every finite graph |
| | `HeilmannLieb` 🆕 | Interlacing: if `q` alternates at the simple roots of `p`, then `X p − q` is real-rooted and interlaced by `p` |
| | `HeilmannLiebBound` 🆕 | Weighted Gershgorin (Collatz–Wielandt); Heilmann–Lieb bound: the roots of `μ(G)` lie in `[−2√(Δ−1), 2√(Δ−1)]` for maximum degree `≤ Δ`, `Δ ≥ 2` |
| | `LogConcave` 🆕 | The matching numbers of a finite graph are log-concave (Heilmann–Lieb), from real-rootedness and Newton's inequality |
| | `HeilmannLiebEdgeBound` 🆕 | Edge-local Heilmann–Lieb bound: the matching polynomial of a finite connected graph which is not a star has all its roots in `[-B, B]`, `B` the maximum over edges of `√(dₓ-1) + √(d_y-1)`; the same for the adjacency eigenvalues of a tree; the bound fails for every star |
| `Combinatorics.SimpleGraph.MultiplicityGirth` | `Incidencia` 🆕 | The number of binary zero-boundary edge sets is at most 2^(m + c − v), counting only incident vertices and components on the support. The proof uses the kernel of the transposed incidence matrix. |
| | `BettiVariable` 🆕 | For Hamilton paths with common endpoints, or Hamilton cycles, the number of distinct unoriented edge sets is bounded by 2^b for the Betti number of the graph of variable edges. |
| | `CostePlanar` 🆕 | A combinatorial plane drawing with componentwise Euler counts and facial circuits gives the lower bound (b + 1)/2 for fractional cost and the corresponding edge bound at a given girth. |
| | `BrazosTheta` 🆕 | The optimal fractional cost of b + 1 parallel arms is (b + 1)/2. Equal integral arm lengths attain the even-girth bound in the arm model. |
| | `CuotaVariable` 🆕 | Hamilton paths with fixed endpoints and Hamilton cycles give integral quotas on the variable graph. Each quota is one or two and strictly below the local degree. Missing edges give a global size bound. |
| | `CuotasFirmadas` 🆕 | A signed binary 3 × 3 table with fixed row and column quotas has at most six patterns, or three when the first column is fixed. Both bounds are sharp. Exterior choices give a conditional bound on the total. |
| | `Empaquetamiento` 🆕 | Separation inequalities give disjoint regions away from a diagonal band. Given the measure bounds, packing and Cauchy yield order estimates, including the two-walk case. |
| | `Semilla18` 🆕 | Eighteen distinct undirected Hamilton path edge sets on a 16-vertex core, verified by explicit vertex orders with common endpoints. |
| | `Periodos18` 🆕 | Permutations of four ports give exact periods six for endpoint pairings and twelve for individual labels in the arm extension. |
| | `Recorridos18` 🆕 | Explicit alternating walks in a pair of extended arms have the required adjacencies and endpoints for every admissible length. |
| | `Cobertura18` 🆕 | For both choices on each of two extended arms, the walks and reserved endpoints cover exactly the required vertices, without repetition. |
| | `Orden18` 🆕 | The least admissible arm length yields 3g² ≤ 4n ≤ 3g² + 172g for the prescribed count. Circular distance bounds the length of a projected walk with one short link. |
| | `OrdenDeCamino` 🆕 | A nonrepeating vertex list is determined by its starting vertex and its undirected consecutive pairs. |
| | `Sustituir` 🆕 | Replacing undirected edges by ordered segments preserves specified adjacencies and endpoints, counts the inserted vertices and allows recovery when their labels are fresh. |
| | `CodigosEnteros` 🆕 | A lower slope bound and an integral step inequality force eventual equality on each residue class. A separate identity gives the corresponding step of the binary Griesmer sum. |
| | `CinturaPar` 🆕 | A finite simple graph has girth at least g exactly when every nonempty edge set with zero binary boundary contains at least g edges. Each edge of such a set lies on a cycle within the set. |
| | `CuotasGlobales` 🆕 | Counting incidences on the support of the variable graph bounds the number of quota-one vertices. Given their pairing into stretches and endpoints, this yields the stretch and order formulas. |
| | `Enlaces18` 🆕 | Arbitrary nonnegative integer weights on the links of a pair of extended arms give an exact traversal count independent of both local choices. |
| | `Intercalar18` 🆕 | Inserting a list of vertices for each directed step transports adjacency and endpoints. Visit counts split into old vertices and inserted interiors. |
| | `Etiquetas18` 🆕 | The endpoint labels of the core are preserved in both arm orientations. Removing them from each pair of routes leaves precisely the fresh sites. |
| | `Interior18` 🆕 | Inserting subdivided long and transverse links gives each pair of arm interiors a visit count independent of its two selection bits. |
| | `Poblacion18` 🆕 | The common list of core, arm and link vertices has the exact prescribed length for the least admissible extension. |
| | `Disjuntos18` 🆕 | Core vertices, fresh arm sites and all link interiors occupy pairwise disjoint labels in the common vertex list. |
| | `Claves18` 🆕 | Each of the eighteen core selections splits into five old links, the retained edges and six uniquely identified replacement edges. |
| | `Montaje18` 🆕 | All eighteen extended vertex lists are permutations of the common population with the same endpoints and distinct sets of unoriented steps. |
| | `OrdenHamilton` 🆕 | Permutations with common endpoints and distinct unoriented steps give distinct Hamilton path edge sets in their finite simple union graph. |
| | `Caminos18` 🆕 | The extended construction admits eighteen distinct Hamilton paths with common endpoints and order 3g²/4 + O(g). This step computes the order and paths only. A girth bound is a separate requirement. |
| | `Adyacencia18` 🆕 | A symmetric relation containing the connectors, arm chains and prescribed links contains every adjacency of the finite graph carrying the eighteen paths. |
| | `CorteTramos` 🆕 | A cut certificate for every edge of a chain extends the lower bound on circuit length when the chain is added to a relation. |
| | `CorteCintura` 🆕 | A bound on closed trails descends along injective maps and gives the corresponding bound on the extended girth of a simple graph. |
| | `Brazos18` 🆕 | The six extended arms and both connectors have no short circuit when twice the arm length is at least the prescribed girth. |
| | `Circulo18` 🆕 | Circular projection is nonexpanding on the arms and sends opposite endpoints of every transverse link to distance s − 3. |
| | `Carriles18` 🆕 | Adding the transverse and long paths preserves the girth lower bound by disjoint interiors and circular separation. |
| | `Marco18` 🆕 | The abstract relation certified by chain cuts covers the edges of every one of the eighteen Hamilton paths. |
| | `Cintura18` 🆕 | For g ≥ 3 and k ≤ 18 the constructed graph has girth at least g. It attains an upper bound 4Tₖ(g) ≤ 3g² + 172g for the minimum order. |
| | `RangoAsintotico` 🆕 | Assuming the metric graph sparsity inequality, the rank is bounded in the linear edge regime and has an explicit estimate in the quadratic regime. |
| | `OrdenInferior` 🆕 | The counting and packing inequalities imply an explicit lower bound with error 49g√g on four times the order. |
| | `RangoUnion` 🆕 | Rank, order and girth estimates pass from Hamilton path families to the simple union graph. |
| | `DatosInferiores` 🆕 | A finite Hamilton family induces the degree quotas and counting data that enter the lower bound. |
| | `ErrorAsintotico` 🆕 | Under the sparsity, edge and packing hypotheses, the minimum order for 16 through 18 paths differs from 3g²/4 by O(g^(3/2)). |
| | `PasoEmpaquetamiento` 🆕 | Metric separation and the area hypotheses imply the length deficit inequality used in the packing estimate. |
| | `CuotaPar` 🆕 | Under a fixed incidence quota, parity-preserving changes force the intersection of two even changes to be even. |
| | `ParSaturado` 🆕 | Saturating the cycle-space cardinality bound realizes every even change as a difference from the chosen path. |
| | `RangoSaturado` 🆕 | A saturated family with the same degree quotas requires at least b times the girth in variable edges. In rank four this covers families of at least sixteen paths. |
| | `Subdivision33` 🆕 | A grid of subdivided branches admits private edges. The branch endpoints are recorded. |
| | `Interiores33` 🆕 | Interior vertices and incident edges in a subdivided grid. |
| | `Firma33` 🆕 | Along a subdivided grid, parity forces the difference of paths once the exterior and the first edges are fixed. |
| | `Tablero33` 🆕 | With fixed exterior, the possible Hamilton path signatures in a subdivided 3 by 3 bipartite graph number at most six. |
| | `Rectangulos33` 🆕 | Rectangle flips supply distinct even changes in the subdivided grid. |
| | `RangoCinco33` 🆕 | At rank five, the exterior and signature counts exclude the subdivided bipartite grid. |
| | `RangoSubgrafo` 🆕 | A finite graph of cycle rank at least b contains a spanning subgraph of rank exactly b. |
| | `Triangulos5` 🆕 | Private edges of the ten branches of a subdivided complete graph on five vertices force cycle rank at least six. |
| | `AristasMinimas` 🆕 | Sixteen or more paths force at least three times the girth in variable edges under the stated rank-five and rank-six inputs. |
| | `Casos18` 🆕 | The rank laws, sparsity and packing imply the order estimate and the asymptotic for 16 through 18 paths. |
| | `MargenCruces18` 🆕 | A separating potential with a one-unit toll across the two triples of arms rules out cycles shorter than u+2 after the short links are added. |
| | `MargenLargos18` 🆕 | The ends of each long link are nonadjacent in the base graph. The resulting separation yields the same u+2 bound. |
| | `Margen18` 🆕 | Using u=g−2 gives an order bound 4T≤3g²+104g+253 for g≥5 and k≤18, and 94 vertices at girth nine. |
| | `Tapa18` 🆕 | Two actual Hamilton orders exhibit the required closing edges of a cap in the path union. |
| | `CicloTapa18` 🆕 | The cap closes a simple cycle of length u+2. The reduced construction has girth exactly g for g≥5. |
| | `MarcasCamino` 🆕 | Ordered marks on a finite integer interval determine disjoint stretches with a total length bound. |
| | `IndicesCamino` 🆕 | Counting the positions of marked vertices along a Hamilton path. |
| | `TramosCamino` 🆕 | Stretches outside the variable graph have the prescribed boundary and pairwise disjoint nonempty edge sets. |
| | `TramosFamilia` 🆕 | Every such stretch is common to the path family. Their exact count and total length give the order inequality. |
| | `DistanciaPar` 🆕 | Distances between ordered pairs of vertices used for the packing estimate. |
| | `SeparacionTramos` 🆕 | Separation of oriented stretches follows from parity, girth and a surviving common edge. |
| | `BolasOctavos` 🆕 | Disjointness of the diagonal band and the open balls on two shifted grids. |
| | `PuntosArista` 🆕 | Coordinates of sample points along directed edges, in eighths of a unit. |
| | `RayosArista` 🆕 | Counting samples along a cycle through a chosen nonbridge edge, without repeats. |
| | `AreaBola` 🆕 | Each oriented ball contains at least four times the square of the positive part of g minus twice the stretch length. |
| | `AreaBanda` 🆕 | Each section of the diagonal band contains at least 4g sampled points. |
| | `AreaProducto` 🆕 | Counting on a finite product yields the exact packing inequality with the diagonal band removed. |
| | `EmpaquetamientoExacto` 🆕 | The packing and order inequalities for Hamilton path families follow from girth without geometric inputs. |
| | `Resultado18` 🆕 | The order estimate and asymptotic for 16 through 18 paths now require only the rank and sparsity hypotheses. |
| | `ParejasFilas` 🆕 | Counting pairs of entries in a rectangle-free incidence array bounds the square of its size. |
| | `AcordesCortos` 🆕 | Girth controls short traces with the same ends and prevents rectangles with a private edge. |
| | `BloquesCamino` 🆕 | A consecutive path decomposition assigns bounded stretches to anchors, including the final incomplete block. |
| | `AcordesCamino` 🆕 | Counting chords of a Hamilton path gives a quadratic bound on their number for order at most the square of the girth. |
| | `OmisionesCuadraticas` 🆕 | Variable edges in at most eighteen Hamilton rows satisfy the explicit sparsity estimate in the quadratic regime. |
| | `CentrosSoporte` 🆕 | Select separated centers covering each component of the nonisolated support. |
| | `BolasCentros` 🆕 | Disjoint balls along incident cycles bound the number of centers in terms of the support size. |
| | `LecturaBinaria` 🆕 | Binary edge labels can be recovered from vertex and ordered-center readings. |
| | `RangoCentros` 🆕 | The covering and encoding bounds yield a uniform estimate on cycle rank, including disconnected graphs. |
| | `ErrorCentros` 🆕 | Quantitative bootstrap estimates for the covering argument in the quadratic and linear regimes. |
| | `DispersionCaminos` 🆕 | A finite Hamilton family with at least 3g variable edges yields the required lower bound without an external sparsity assumption. |
| | `DosEntradas18` 🆕 | For 16 through 18 paths the main term and error follow from only the rank-five classification and rank-six inequality. |
| | `RaizComun` 🆕 | Identifying one root in each connected component yields a connected graph and keeps distinct vertices within a component. |
| | `AristasRaiz` 🆕 | Identification of the roots induces an edge bijection and preserves the cycle rank. |
| | `CinturaRaiz` 🆕 | Parity in each component shows that identifying the roots cannot shorten the girth. |
| | `SistoleConexa` 🆕 | The connected rank-six systolic inequality implies the unrestricted rank-six inequality. |
| | `EntradasConexas` 🆕 | The lower error estimate and the asymptotic formula reduce to the rank-five law and the connected rank-six systolic inequality. |
| | `NucleosFinitos` 🆕 | For a finite family of kernels, capping lengths at the prescribed distance preserves feasibility, including singleton and doubleton circuits. |
| | `MinimoNucleos` 🆕 | Minimum integral length in a nonempty family of kernels is attained with capped edge lengths. |
| | `CosteEscalado` 🆕 | Scaled lower bounds, rational gaps and ceiling estimates for the finite integral length problem. |
| | `TraslacionNucleos` 🆕 | Under a price certificate, rounding, active kernel selection and translation give an eventual step inequality. |
| | `PeriodoNucleos` 🆕 | A finite kernel model with certified prices has periodic scaled excess and an eventual affine recurrence. |
| | `CuentaMascaras` 🆕 | Bit-mask population counts with a verified decomposition into four bytes. |
| | `SelectorCoberturas` 🆕 | Soundness of the search for coverage indices over finite bit masks. |
| | `BloquesMascaras` 🆕 | Soundness of the decomposition into search segments while preserving cross-segment restrictions. |
| | `TablaMascaras` 🆕 | Kernel-checked search over 360 admissible masks for an index from the covering table. |
| | `ProductosCinco` 🆕 | Certified binary and ternary products for five coordinates and characterization of matching rows. |
| | `FamiliasPlenas` 🆕 | A full-rank binary family of at least sixteen five-bit rows has no nontrivial ternary linear annihilator. |
| | `CeldasCompletas` 🆕 | All binary and ternary coefficient pairs on five coordinates are covered by the checked finite classification. |
| | `CoberturaDoble` 🆕 | Six nonzero binary words give coverage at most two on parities representable by ternary linear forms on the prescribed rows. |
| | `CifrasCinco` 🆕 | Evaluation of a five-coordinate linear form using binary or ternary digits. |
| | `CincoColumnas` 🆕 | Selecting independent columns preserves rows and admits coordinate representatives of their linear combinations. |
| | `ProyeccionCinco` 🆕 | The projected family has full binary rank and retains the cardinality of the original set of rows. |
| | `ColumnasTernarias` 🆕 | Ternary independence of the selected columns and representation of all parity columns. |
| | `SeisFilas` 🆕 | Six nonzero binary row combinations cover every column at most twice under the rank and cardinality assumptions. |
| | `FilasCerradas` 🆕 | A binary row family of size at least sixteen and rank at most four exhausts its span. |
| | `IncidenciaSignos` 🆕 | Rank lower bound for signed incidence over any field by propagation along walks in a spanning component. |
| | `CambiosCuota` 🆕 | Binary differences of equal-quota rows have rank at most the cycle rank over each field used in the reduction. |
| | `LongitudFilas` 🆕 | Weight lower bounds for nonempty even subgraphs imply the systolic bound from six bounded-coverage words. |
| | `CasosFilas` 🆕 | At rank five, equal-quota rows force either the required cost lower bound or closure of their differences under addition. |
| | `FamiliasCerradas` 🆕 | Peeling minimal nonempty members from a binary family closed under addition with balanced intersections. |
| | `CosteCinco` 🆕 | For at least sixteen distinct equal-quota rows on a variable graph of cycle rank five, the number of edges is at least three times the girth parameter. |
| | `UnaEntrada18` 🆕 | The quantitative error bound and asymptotic formula for sixteen to eighteen Hamilton paths follow from the connected rank-six inequality alone. |
| | `OrdenPareja` 🆕 | Four arithmetic cases for the minimum order formula and the order count of the proposed construction given its path lengths. |
| | `PocasDiferencias` 🆕 | A lower bound for two paths from the quota, parity and vertex counts when the number of discrepancies is small. |
| | `UmbralesPareja` 🆕 | Moore and area thresholds for the lower bound on the order of a pair of Hamilton paths. |
| | `MuchasDiferencias` 🆕 | The arithmetic part of the order lower bound from the counting, area and Moore hypotheses. |
| | `DenominadorNucleos` 🆕 | A common scale with ties and eventual periodicity for a finite set of kernels from their scaled optima. |
| | `LongitudesSimples` 🆕 | Elementary size and rank bounds on simple graphs and the lower bound for the rank-four length at distance three. |
| | `LongitudCuatro` 🆕 | The exact value eight at rank four and distance three for simple graphs. |
| | `LongitudEnlaces` 🆕 | Positive link lengths, exceptional shortenings and their sum in the two-walk construction. |
| | `PuertosAntipodas` 🆕 | Parity, symmetry and horizontal edges of the antipodal construction for two walks. |
| | `BloquesAntipodas` 🆕 | Distinctness, length and permutation of the vertices of each row of the two-walk construction. |
| | `TraslacionAntipodas` 🆕 | A translation traversal of antipodal links, including the first port and consecutive blocks. |
| | `CentroAntipodas` 🆕 | The chain of the middle blocks in the translated antipodal construction. |
| | `RecorridoAntipodas` 🆕 | The two rows of the antipodal construction visit the prescribed vertices by adjacent steps. |
| | `PaseosAntipodas` 🆕 | Realization of the two translated rows as Hamilton paths with common endpoints and distinct edge sets. |
| | `CierreAntipodas` 🆕 | Closing the two antipodal paths into Hamilton cycles and distinguishing them by their edge sets. |
| | `OrdenesPareja` 🆕 | The constructed paths and cycles have the claimed order and are admissible given the girth lower bound. |
| | `RamasMoore` 🆕 | Directed edge extensions, short traces and the exclusion of premature returns. |
| | `ChoquesMoore` 🆕 | Disjointness and uniqueness in the two short rooted trees of the Moore bound. |
| | `CuentaMoore` 🆕 | Counting paths in the rooted trees gives the vertex and edge upper counts. |
| | `SumaMoore` 🆕 | A finite double count over the darts of the graph and a lower bound for vertex volume. |
| | `MediaMoore` 🆕 | Growth of extension counts from minimum degree at least two and average degree at least three. |
| | `CotaMoore` 🆕 | The two non-strict Moore bounds for a finite nonempty simple graph with minimum degree at least two and average degree at least three. |
| | `GrafoDensoPareja` 🆕 | The dense branch from the Moore bound for the union graph. |
| | `AbrirCiclo` 🆕 | Opening one Hamilton cycle and the parity properties of path and cycle differences. |
| | `DatosPareja` 🆕 | Common formulation of an ordered pair of Hamilton paths or cycles. |
| | `DiferenciasPareja` 🆕 | Even differences, radius and the lower bound in the dense branch. |
| | `MarcasPareja` 🆕 | Marked vertices, free incidences and exclusion of bridges. |
| | `EnlacesPareja` 🆕 | Link data and separation of endpoints. |
| | `PuertosPositivos` 🆕 | Incidences at positive ports and injectivity. |
| | `DiscosPuertos` 🆕 | Disjoint discs around distinct ports. |
| | `AreaPuertos` 🆕 | Embedding and area bound for the system of ports. |
| | `DesdoblarPuertos` 🆕 | Splitting the ports and counting the projected edges. |
| | `ProyectarPuertos` 🆕 | Projection of traces and preservation of the girth lower bound. |
| | `IncidenciasPuertos` 🆕 | Stars, counts and supports of port incidences. |
| | `EmparejarColores` 🆕 | Pairing edges of the two colors. |
| | `GradosPuertos` 🆕 | Regularity and girth of the auxiliary graph. |
| | `EnlacesNulos` 🆕 | Counts including links of length zero. |
| | `SeparacionNulos` 🆕 | Separation and distinct ports of zero links. |
| | `EmpaquetarPareja` 🆕 | Packing argument in the large-radius case. |
| | `CirculoUnico` 🆕 | The unique alternating circle in the small-radius case. |
| | `DistanciaCircular` 🆕 | Circular distance and the antipodal gap. |
| | `ArcosUnicos` 🆕 | Arcs and distinct variable edges. |
| | `PosicionesEnlaces` 🆕 | Positions of links, antipodal bounds and total length. |
| | `VecinosEnlaces` 🆕 | Neighbouring links and their paired endpoints. |
| | `CobroCircular` 🆕 | Cyclic shifts and the local charging inequality. |
| | `CargosPareja` 🆕 | The summed charging inequality on the circle. |
| | `AlternarCirculo` 🆕 | Alternation and opposite colors on the circle. |
| | `ParMonocromo` 🆕 | Exclusion of a monochromatic pair. |
| | `EnlacesRectos` 🆕 | Characterization and counting of straight links. |
| | `RectosVecinos` 🆕 | Separation of neighbouring straight links. |
| | `SaturarCirculo` 🆕 | Saturation and gaps on the alternating circle. |
| | `CosteRectos` 🆕 | Cost of bent links and the parity correction. |
| | `InferiorPareja` 🆕 | The unconditional lower bounds for two Hamilton paths or two Hamilton cycles at every feasible order and girth at least three. |
| | `AristasTablero` 🆕 | Even edge subsets and reduction of the girth bound to a frame. |
| | `IndicesTablero` 🆕 | Distinct rim and rail indices and disjointness of the two edge families. |
| | `EnlaceEntero` 🆕 | Every occupied strand runs between both end ports. |
| | `ExtremosActivos` 🆕 | Active endpoints and incident rims in the witness. |
| | `CosteTablero` 🆕 | Counting the cost of the selected rim and rail edges. |
| | `RecorrerPuertos` 🆕 | Traversing nonempty consecutive ports in the rim. |
| | `AvanceCircular` 🆕 | Counting new ports along a circular traversal. |
| | `CeroUnoTablero` 🆕 | Lower bounds for edge sets using zero links or one link. |
| | `CubrirPuertos` 🆕 | Minimum rim cost and the additional cost forced by port coverage. |
| | `CinturaPareja` 🆕 | The girth bound for both optimal witnesses. |
| | `MinimosPareja` 🆕 | The two minima exist and their four parity formulas hold for every h at least two. |
| | `UnionPareja` 🆕 | Equivalence with the exact edge unions of two Hamilton paths or cycles, and their least orders at every girth at least three. |
| | `NodosTheta` 🆕 | Distinct vertex levels and edges of the theta graph. |
| | `GrafoTheta` 🆕 | Numbering vertices and counting edges and vertices in the theta graph. |
| | `RecorridoTheta` 🆕 | Paths along each arm and connectivity. |
| | `CircuitosTheta` 🆕 | Edge-disjoint arms and a simple circuit from any pair. |
| | `CarasTheta` 🆕 | Faces, cycle rank and Euler counts for a combinatorial drawing of the theta graph. |
| | `DosBrazosTheta` 🆕 | Two whole arms in any cycle of the theta graph. |
| | `CinturaTheta` 🆕 | Exact even girth of a theta graph with equal length arms. |
| | `OptimoTheta` 🆕 | A drawing attaining the normalized planar cost at each positive rank. |
| | `CorolarioBT` 🆕 | The Bollobás–Thomason bound for Hamilton cycles, its exact equality criterion and the midpoint identity. |
| | `ComparacionPlanar` 🆕 | An explicit simple bipartite graph for the planar comparison. |
| | `RangoComparacion` 🆕 | Cycle rank and girth of the bipartite comparison graph. |
| | `CosteComparacion` 🆕 | Uniform weights, a strict cost comparison and exclusion of a face drawing. |
| | `RecorteCoste` 🆕 | Capping weights at one preserves feasibility and weakly decreases cost. |
| | `MinimoCoste` 🆕 | Compactness and existence of a minimum on a fixed graph. |
| | `LongitudPositiva` 🆕 | Existence and elementary estimates for the minimum code length. |
| | `LongitudUno` 🆕 | The exact rank-one length and a one-step bound. |
| | `ExtremoAristas` 🆕 | Extremal edge counts for girth, including connected witnesses. |
| | `ArbolLongitud` 🆕 | Trimming edges while retaining connectedness and the desired rank. |
| | `FormulaExtremal` 🆕 | Exact expression for the length in terms of the extremal edge count. |
| | `NucleoReal` 🆕 | Clipping a finite constraint system and existence of a real optimum. |
| | `EscalaReal` 🆕 | Rescaling a feasible point and turning a rational price into a certificate. |
| | `LimpiarPesos` 🆕 | Clearing denominators converts a rational optimum into an exact integer certificate. |
| | `DimensionCodigo` 🆕 | Dimension of the binary cycle code from the incidence map. |
| | `SoporteCodigo` 🆕 | Cardinality and parity of supports of codewords. |
| | `DistanciaCodigo` 🆕 | Minimum Hamming distance and the exact code parameters. |
| | `LongitudCodigo` 🆕 | Equality of length sets for graphs and cycle codes, and the extremal formula. |
| | `MedidaSistolica` 🆕 | The metric systole as a supremum of normalized lengths. |
| | `MasaUnitaria` 🆕 | The systolic inequality for finite simple graphs and minimum lengths. |
| | `RecorteSistole` 🆕 | Rank reduction and monotonicity of the reciprocal systole. |
| | `PrecioSistolico` 🆕 | The reciprocal systole as the infimum of connected graph costs. |
| | `TechoCodigo` 🆕 | The ceiling bound, rank-one price and strict planar gap. |
| | `SistoleDieciocho` 🆕 | The order estimate for sixteen to eighteen paths assuming only the rank-six scalar bound. |
| | `RestriccionesGrafo` 🆕 | The family of cycle constraints and its finite size. |
| | `PreciosGrafo` 🆕 | Identification of graph prices with the real cycle system. |
| | `SoportesPares` 🆕 | Even supports counted by the rank of the binary cycle space. |
| | `MinimoSinPuentes` 🆕 | A minimum has a bridgeless realization. |
| | `GradosNucleo` 🆕 | Branch vertices and degree excess at fixed rank. |
| | `CadenasNucleo` 🆕 | Cycles are constant along each chain of degree-two vertices. |
| | `IncidenciasCadena` 🆕 | Incidence counts of the chains at their branch vertices. |
| | `NumeroCadenas` 🆕 | At most three times the rank minus three chains. |
| | `CocientePesos` 🆕 | Compressing weights along chains and a section for lifting them. |
| | `ProgramaReducido` 🆕 | Feasibility and cost for a compressed cycle system. |
| | `CatalogoNucleos` 🆕 | Finiteness of the family of realizable cycle systems. |
| | `LongitudReducida` 🆕 | The nonempty finite catalog and its lower bounds for cost and length. |
| | `PerturbacionNucleo` 🆕 | Feasible perturbations of the active constraint system. |
| | `CaraExtrema` 🆕 | An extreme point of the compact optimal face with no nonzero active direction. |
| | `FilasRacionales` 🆕 | A rational left inverse for the active constraint rows. |
| | `OptimoRacional` 🆕 | Rational optima and unconditional scaled prices for finite cycle systems. |
| | `PendienteMinima` 🆕 | The least real price determines the slope of a finite nonempty family. |
| | `MultigrafoBinario` 🆕 | Binary incidence constraints for labelled edges, including loops and parallel edges. |
| | `SoporteMultigrafo` 🆕 | Parity and supports of incidence solutions. |
| | `LecturaSimple` 🆕 | Recovery of rank, girth and length in the simple case. |
| | `EtiquetasCodigo` 🆕 | The weighted incidence representation of a simple graph. |
| | `AristasUnitarias` 🆕 | Distance at least three excludes loops and parallel unit edges. |
| | `ParidadContraccion` 🆕 | Restoring binary labels across an edge contraction. |
| | `ContraerCero` 🆕 | Contraction of an edge of weight zero preserves the weighted constraints. |
| | `BosqueCeros` 🆕 | Zero-weight edges form a forest and can all be contracted. |
| | `ParidadSubdivision` 🆕 | Subdividing a weighted edge enforces equal labels on its pieces. |
| | `SubdividirPeso` 🆕 | Subdivision preserves total length and distance, and decreases the remaining excess weight. |
| | `RealizarLongitud` 🆕 | Realization of integer lengths in a simple graph and exact equality with the catalog minimum. |
| | `PrecioCatalogo` 🆕 | The optimal catalog price is the reciprocal of the metric systole. |
| | `MaximoSistole` 🆕 | Attainment of the metric systole and the minimum real cost. |
| | `TraslacionGrafica` 🆕 | The discrete translation law for minimum graph lengths. |
| | `PeriodicidadCodigo` 🆕 | The complete period, ceiling bounds, exact multiples and bounded periodic excess of binary cycle code lengths. |
| | `EstrellasSistole` 🆕 | Weighted stars, their incidence counts and total cost, including vertices outside the support. |
| | `TopesSistole` 🆕 | Effective rank and a bound on the number of active vertices in a dense incidence model. |
| | `VecindadesSistole` 🆕 | Five-edge neighbourhoods of a simple cubic graph and the sum of their weights. |
| | `PromediosSistole` 🆕 | The double counts of stars and five-edge neighbourhoods in ranks three and six. |
| | `CriterioSistole` 🆕 | Recovering the scalar systolic inequality from integral cycle-code lengths. |
| | `RangoEtiquetado` 🆕 | Dimension of the realised binary space after requiring selected coordinates to vanish. |
| | `SuprimirEtiquetas` 🆕 | Rank lost by restricting the binary space on a subset of edge labels. |
| | `CosteRestante` 🆕 | Distance and total weight of the residual code after suppressing edge labels. |
| | `ParidadEstrellas` 🆕 | Vertex parity constraints that force a whole star or edge neighbourhood to vanish. |
| | `SistoleCubica` 🆕 | The cubic rank-three bound and rank-six reduction to the rank-three price. |
| | `CicloCorto` 🆕 | The short-cycle estimate for loops and parallel edges in ranks three and six. |
| | `TrasladoSistole` 🆕 | Preservation of total cost and the positive-distance constraint when reducing an incidence model. |
| | `ReduccionSistole` 🆕 | Removing low-valence vertices before treating the dense case. |
| | `EscisionVertice` 🆕 | Projection of admissible binary words after splitting a vertex. |
| | `CosteEscision` 🆕 | The splitting map preserves dimension, total weight and the distance constraint. |
| | `GradosEscision` 🆕 | The valences of the two new vertices and the unaffected vertices in a split. |
| | `EscisionCubica` 🆕 | Reducing a dense model to the cubic case by weight-preserving vertex splits. |
| | `SistoleRangoSeis` 🆕 | The rank-three price and the Kennard–Wiemeler–Wilking upper bound for the rank-six systole. |
| | `DieciochoCompleto` 🆕 | Unconditional estimates for 16 to 18 Hamilton paths, including the explicit error and construction. |
| | `EscalaSistole` 🆕 | Integral certificates and scaling for the systolic price test. |
| | `PrecioDosTres` 🆕 | Sharp rank-two and rank-three prices and a binary realization of the three active edge classes. |
| | `RecurrenciaSistole` 🆕 | Recurrence from counting active stars and edge neighbourhoods. |
| | `PreciosIntermedios` 🆕 | Lower estimates in ranks four, five and eight, with the exact rank-four value. |
| | `PotencialesTabla` 🆕 | A distance certificate for weighted cycle inequalities by vertex potentials. |
| | `TestigoMoebius` 🆕 | The eight-vertex Möbius ladder as a rank-five witness. |
| | `TestigoPetersen` 🆕 | The Petersen graph as a rank-six witness. |
| | `TestigoHeawood` 🆕 | The Heawood graph as a rank-eight witness. |
| | `TestigoF14` 🆕 | A fourteen-vertex graph of girth six attaining the proposed upper bound for rank seven. |
| | `TestigoBipartito` 🆕 | A complete bipartite graph as a length-sixteen rank-nine witness. |
| | `TramoSistolico` 🆕 | Exact prices for the first six positive ranks and for rank eight. |
| | `TrianguloSistole` 🆕 | Systolic lower bounds from triangles in ranks seven and nine. |
| | `ComponenteCubica` 🆕 | Cubic component rank and the total size of a closed set of vertices. |
| | `PartirCubica` 🆕 | The distance bound in two disjoint cubic parts of a graph. |
| | `TransponerCubica` 🆕 | Individual wires under transposition in a binary incidence table. |
| | `ComprobarRamas` 🆕 | Elementary branch checks for completing triangle-free cubic graphs. |
| | `FilasCubicas` 🆕 | Permutation and edge insertion in partial adjacency matrices. |
| | `GradoBits` 🆕 | Counting the three neighbours recorded by a row of bits. |
| | `CambiarIndices` 🆕 | Relabelling a child in a table of branch certificates. |
| | `EtiquetaCubica` 🆕 | Compatibility of a partial picture with a change of vertex labels. |
| | `CrecerCubica` 🆕 | Extending a partial picture by a new label or a pivot edge. |
| | `VecinosCubica` 🆕 | A missing neighbour supplies an open index in a cubic picture. |
| | `AccesoCobertura` 🆕 | Finding a requested row in the verified branch table. |
| | `RamaUniversal` 🆕 | Soundness of a full table of branches through its root. |
| | `ComprobarCircuitos` 🆕 | Circuit certificate checks and a verified example on a square. |
| | `ContarCircuitos` 🆕 | Edge capacities and occupancy counts for a list of circuits. |
| | `ParidadCircuitos` 🆕 | Even incidence parity for each accepted closed walk. |
| | `LeerCircuitos` 🆕 | Reading a circuit as a nonzero codeword in a partial picture. |
| | `PrecioCobertura` 🆕 | Weighted price bound certified by a packing of circuits at a leaf. |
| | `ControlesCubicos` 🆕 | Rejection of omitted branches, invalid maps, empty circuits and short lists. |
| | `TablaDoce` 🆕 | Nineteen checked levels for the triangle-free cubic cases on twelve vertices. |
| | `SistoleSiete` 🆕 | The sharp value 10/3 for the rank-seven systolic price. |
| | `TablaDieciseis24` 🆕 | Circuit packing certificates for all 801 leaves of the cubic tree on sixteen vertices. |
| | `TablaDieciseis23P0` 🆕 | Cubic table certificates on sixteen vertices at 23 edges, block 0. |
| | `TablaDieciseis23P1` 🆕 | Cubic table certificates on sixteen vertices at 23 edges, block 1. |
| | `TablaDieciseis23P2` 🆕 | Cubic table certificates on sixteen vertices at 23 edges, block 2. |
| | `TablaDieciseis23P3` 🆕 | Cubic table certificates on sixteen vertices at 23 edges, block 3. |
| | `TablaDieciseis22P0` 🆕 | Cubic table certificates on sixteen vertices at 22 edges, block 0. |
| | `TablaDieciseis22P1` 🆕 | Cubic table certificates on sixteen vertices at 22 edges, block 1. |
| | `TablaDieciseis22P2` 🆕 | Cubic table certificates on sixteen vertices at 22 edges, block 2. |
| | `TablaDieciseis22P3` 🆕 | Cubic table certificates on sixteen vertices at 22 edges, block 3. |
| | `TablaDieciseis22P4` 🆕 | Cubic table certificates on sixteen vertices at 22 edges, block 4. |
| | `TablaDieciseis22P5` 🆕 | Cubic table certificates on sixteen vertices at 22 edges, block 5. |
| | `TablaDieciseis22P6` 🆕 | Cubic table certificates on sixteen vertices at 22 edges, block 6. |
| | `TablaDieciseis22P7` 🆕 | Cubic table certificates on sixteen vertices at 22 edges, block 7. |
| | `TablaDieciseis21P0` 🆕 | Cubic table certificates on sixteen vertices at 21 edges, block 0. |
| | `TablaDieciseis21P1` 🆕 | Cubic table certificates on sixteen vertices at 21 edges, block 1. |
| | `TablaDieciseis21P2` 🆕 | Cubic table certificates on sixteen vertices at 21 edges, block 2. |
| | `TablaDieciseis21P3` 🆕 | Cubic table certificates on sixteen vertices at 21 edges, block 3. |
| | `TablaDieciseis20P0` 🆕 | Cubic table certificates on sixteen vertices at 20 edges, block 0. |
| | `TablaDieciseis20P1` 🆕 | Cubic table certificates on sixteen vertices at 20 edges, block 1. |
| | `TablaDieciseis20P2` 🆕 | Cubic table certificates on sixteen vertices at 20 edges, block 2. |
| | `TablaDieciseis20P3` 🆕 | Cubic table certificates on sixteen vertices at 20 edges, block 3. |
| | `TablaDieciseis19P0` 🆕 | Cubic table certificates on sixteen vertices at 19 edges, block 0. |
| | `TablaDieciseis19P1` 🆕 | Cubic table certificates on sixteen vertices at 19 edges, block 1. |
| | `TablaDieciseis18` 🆕 | Cubic table certificates on sixteen vertices at 18 edges. |
| | `TablaDieciseisInicio` 🆕 | Root certificate and initial levels of the cubic tree on sixteen vertices. |
| | `SistoleNueve` 🆕 | The lower bound for all rank-nine supports and the sharp systolic price of four. |
| | `TablaSistole` 🆕 | The systolic price inequality, attainment and all sharp values for ranks one through nine. |
| `Combinatorics.TwistedSchur` | `OrbitCatalan` 🆕 | at most Catalan r optimal sets for 2r pairs with distinct sums; at most 2^(s-1) for the adjacent pairs of s residue classes; Catalan r sets need 2r-2 classes |
| `Combinatorics.Words` | `SuffixPrefixAvoidance` 🆕 | Zakharov (2026): suffix-prefix avoiding word sets satisfy `\|A\|·\|B\| ≤ q^(2n)/(e n)` (closes `suffix_prefix_avoidance_bound` of formal-conjectures). |
| `Combinatorics.Zarankiewicz` | `LimitedAugmentedThree` 🆕 | Limited augmented Zarankiewicz number: `z_L(m, 3) = m + 3 + ⌊(m − 2)/2⌋` for all m ≥ 3 (answers Open Problem 1 of arXiv:2608.06050); 🦉 the admissibility lemmas for every width (label lemma, blocks lemma, vertical pairs, one full row, distance form, endpoint bound) in Isabelle (`Isabelle/AFP/Limited_Augmented_Zarankiewicz`, submitted to the AFP). |
| `Combinatorics.Zarankiewicz.Weighted` | `WeightedRelayFusion` 🆕 | Relay inequality (a two-edge block is PSD iff `\|p\| ≤ 2c\|l\|` and `p l ≥ 0`; the paid block has rank one) and star fusion (PSD path of rank two, rank one at the endpoint, rank-one deficit on the leaves) for weighted displays in the 5×4 second-order Zarankiewicz problem ([doi:10.5281/zenodo.24889243](https://doi.org/10.5281/zenodo.24889243)) |
| | `WeightedGramSOS` 🆕 | Gram–SOS equivalence for biquadratic forms: length at most r iff some PSD Gram matrix in the monomials `x_i y_j` has rank at most r, for the note on weighted displays in the 5×4 second-order Zarankiewicz problem ([doi:10.5281/zenodo.24889243](https://doi.org/10.5281/zenodo.24889243)) |
| | `WeightedFixedPair` 🆕 | Fixed-pair lemma: fixed entries `c`, `c l²`, `c l` in a PSD matrix force proportional columns, and deleting the proportional cell preserves the PSD property and the rank, for the note on weighted displays in the 5×4 second-order Zarankiewicz problem ([doi:10.5281/zenodo.24889243](https://doi.org/10.5281/zenodo.24889243)) |
| | `WeightedDescent` 🆕 | Descent step: deleting complete squares from an irreducible (minimal-length) sum leaves an irreducible sum, in an abstract additive setting, for the note on weighted displays in the 5×4 second-order Zarankiewicz problem ([doi:10.5281/zenodo.24889243](https://doi.org/10.5281/zenodo.24889243)) |
| | `WeightedGramEntries` 🆕 | Gram fibre of a biquadratic form: kernel = matrices with vanishing rectangle sums; fixed diagonal, row and column entries and rectangle sums; rows of unoccupied cells vanish in PSD Gram matrices; entries fixed by a missing corner, for the note on weighted displays in the 5×4 second-order Zarankiewicz problem ([doi:10.5281/zenodo.24889243](https://doi.org/10.5281/zenodo.24889243)) |
| | `WeightedIsolatedPair` 🆕 | Fixed-pair lemma from the displayed form: for an isolated two-cell square `c (u + l v)²` not opposite corners of an occupied rectangle, every PSD Gram matrix has proportional columns and deleting `v` keeps PSD and rank, for the note on weighted displays in the 5×4 second-order Zarankiewicz problem ([doi:10.5281/zenodo.24889243](https://doi.org/10.5281/zenodo.24889243)) |
| | `Z2MIdentities` 🆕 | Four polynomial reduction identities for biquadratic displays (eight-square forms of the motifs `M75`, `M86`; weighted star on a 2×2 rectangle; three weighted squares equal two), context: [doi:10.5281/zenodo.24889243](https://doi.org/10.5281/zenodo.24889243) |
| `Dynamics.Ducci` | `DucciHClosed` 🆕 | Algebraic core of Ducci shifts over prime-power scalars and two components. |
| | `DucciFormalPapers` 🆕 | Even-length prime-power shift and the length-four two-prime case on periodic tuples. |
| | `DucciActions` 🆕 | Number of common powers of two finite group elements given a first return. |
| | `DucciAddLift` 🆕 | Lifting congruences for additive endomorphisms near the identity. |
| | `DucciAlignBasis` 🆕 | Aligning bases for the image of an integer matrix, including rank zero. |
| | `DucciAnnihilator` 🆕 | The annihilator of the periodic part in the cyclic polynomial quotient. |
| | `DucciBinarySix` 🆕 | The binary register at length six, its 16 states, cycles and zeta function. |
| | `DucciCRT` 🆕 | A positive exponent satisfying local divisibility constraints while preserving a shift. |
| | `DucciChangeBasis` 🆕 | Unimodular matrix factors from integral bases for a diagonal map. |
| | `DucciConnections` 🆕 | Matching cycle counts on torus torsion and in the prime-field companion register. |
| | `DucciCycleCount` 🆕 | Exact cycle counts up to rotation by the Smith–Möbius formula. |
| | `DucciDensity` 🆕 | Convergence of proportions from truncations and bounds on the omitted terms. |
| | `DucciEvenOrder` 🆕 | First returns from the reversal constraint when the shift order is even. |
| | `DucciFirstReturn` 🆕 | Least positive returns to a subgroup and the factorization at even times. |
| | `DucciFitting` 🆕 | Decomposition into nilpotent and periodic parts for modular Ducci tuples. |
| | `DucciFour` 🆕 | Shift counts at length four in terms of the order of two modulo an odd prime. |
| | `DucciFourier` 🆕 | Fourier diagonalization of the shift and Ducci operators over a field with a primitive root. |
| | `DucciFrob` 🆕 | Reduction of arithmetic Frobenius multipliers on radicals. |
| | `DucciFrobTest` 🆕 | Testing a shift in a residue field using roots and radicals. |
| | `DucciFullOrder` 🆕 | Counting shift classes from a first return when the shift has full order. |
| | `DucciIntegralDiagonal` 🆕 | Integral unimodular diagonalization and unconditional finite kernel counts. |
| | `DucciIntrinsic` 🆕 | Identifying transient time and eventual period in the original tuple coordinates. |
| | `DucciJointCount` 🆕 | Counting two simultaneous additive constraints by a product homomorphism. |
| | `DucciJointDensity` 🆕 | Deducing a four-way distribution from two marginal densities and their intersection. |
| | `DucciJointTheorem` 🆕 | Joint return counts from an integral diagonalization of the return matrix. |
| | `DucciKernelDiff` 🆕 | Successive kernel sizes and the number of tuples with a given transient time. |
| | `DucciLFSR` 🆕 | Conjugacy of the periodic part over a prime field with a linear feedback shift register. |
| | `DucciLengthThree` 🆕 | Shift counts at length three for primes greater than three. |
| | `DucciLocalLift` 🆕 | Lifting periodic relations from a prime power to the next exponent. |
| | `DucciMoebius` 🆕 | Möbius inversion for exact periods and joint transient counts. |
| | `DucciOddOrder` 🆕 | First returns from the reversal constraint when the shift order is odd. |
| | `DucciPhase` 🆕 | A common phase criterion for divisors of the number of shifts. |
| | `DucciPrimeDensity` 🆕 | Natural densities among primes, finite exceptions and differences of sets. |
| | `DucciPrimeDescent` 🆕 | Descent through prime-power factors of the length under a Frobenius identity. |
| | `DucciPrimeOrder` 🆕 | Full shift order for prime moduli coprime to lengths of at least three. |
| | `DucciPrimeReturn` 🆕 | Common phases and ratios of Fourier coordinates over finite fields. |
| | `DucciProjected` 🆕 | Testing shift relations after raising to an exponent coprime to the length. |
| | `DucciPureThree` 🆕 | Order and shift classes at length six for powers of three given the first return. |
| | `DucciRadPrep` 🆕 | Ramification and lifting on the primary components of the modulus. |
| | `DucciRadical` 🆕 | Invariance of shift classes and effective order under radical reduction. |
| | `DucciRamification` 🆕 | Vanishing of a power derivative when the characteristic divides its exponent. |
| | `DucciRamified` 🆕 | Frobenius identities and ramification on the nonzero periodic part. |
| | `DucciRatioOrder` 🆕 | The least admissible multiple and the order of a cyclic intersection. |
| | `DucciRatios` 🆕 | Common phases via ratios of surviving coordinates and their orders. |
| | `DucciRecombine` 🆕 | Recombining periodic relations across prime-power factors. |
| | `DucciReduce` 🆕 | Reduction of periodic tuples, surjectivity and kernel divisibility. |
| | `DucciReturn` 🆕 | First Ducci returns for odd and even shift orders on periodic tuples. |
| | `DucciReversal` 🆕 | Reversal of periodic tuples and its restriction on possible returns. |
| | `DucciShiftCriteria` 🆕 | Common phases, divisibility in a retract and conditional length-six weights. |
| | `DucciSignedOrder` 🆕 | The multiplicative order of three modulo signs. |
| | `DucciSigns` 🆕 | Binary coefficients and comparison of signs modulo a number and its double. |
| | `DucciSixCRT` 🆕 | Combining local return criteria and signs at length six. |
| | `DucciSixCoprime` 🆕 | Sufficiency of the length-six conditions on the factor coprime to six. |
| | `DucciSixCriterion` 🆕 | Necessary and sufficient conditions on primary factors at length six. |
| | `DucciSixDensity` 🆕 | Evaluation of the series for the length-six density calculation. |
| | `DucciSixDistribution` 🆕 | Reduction of the length-six distribution to three residual-order densities. |
| | `DucciSixFirst` 🆕 | First returns at length six for general positive moduli. |
| | `DucciSixLocal` 🆕 | Local tests for even-time shifts at length six. |
| | `DucciSixParity` 🆕 | Parity of return times and shift classes at length six. |
| | `DucciSixSize` 🆕 | Counting shift classes at length six, including powers of three. |
| | `DucciSixStable` 🆕 | The periodic factors at length six over powers of two and three. |
| | `DucciSixThird` 🆕 | An order criterion for divisibility of the length-six shift count by three. |
| | `DucciSixValuation` 🆕 | A valuation criterion for even shift counts at length six for primes above three. |
| | `DucciSixWitness` 🆕 | Periodic witness tuples for the length-six conditions. |
| | `DucciSmallDensity` 🆕 | Reduction of length-three and length-four densities to multiplicative-order laws. |
| | `DucciSmithKernel` 🆕 | The cardinality of a diagonal kernel over a finite residue ring. |
| | `DucciSmithTransport` 🆕 | Invariance of the modular kernel count under unimodular transformations. |
| | `DucciSplitBasis` 🆕 | Extending lifts of an image basis by a basis of the integral kernel. |
| | `DucciStride` 🆕 | Transport of periodic relations along a stride under a Frobenius identity. |
| | `DucciTail` 🆕 | Bounding cyclotomic tails given the finite-level distributions. |
| | `DucciTailCount` 🆕 | Uniform bounds on exceptional residue classes at prime powers. |
| | `DucciTailCover` 🆕 | Covering omitted primes by congruence classes under progression equidistribution. |
| | `DucciThreeValuation` 🆕 | Divisibility of the ternary coefficient, including exponent zero. |
| | `DucciTorus` 🆕 | Real torus torsion, Smith factors of fixed groups and exact-period counts. |
| | `DucciTransient` 🆕 | Propagation of an eventual return and divisibility by the minimal period. |
| | `DucciTransientComplete` 🆕 | Joint counting in a finite nilpotent and recurrent decomposition. |
| | `DucciTupleSmith` 🆕 | Matrix and tuple formulations of the return relation and their counts. |
| | `DucciWPowers` 🆕 | Closed coefficient formulas for powers on the binary and ternary factors. |
| | `DucciWeight` 🆕 | Weighted coordinates and divisibility when the modulus divides the length. |
| | `DucciIII` 🆕 | Collected shift-count criteria and conditional density laws for lengths five and eight. |
| | `DucciIIIChebotarev` 🆕 | Complete splitting and progression densities under Frobenius density hypotheses. |
| | `DucciIIICocycle` 🆕 | Powers of triangular actions and the projector identity for a Frobenius sum. |
| | `DucciIIICyclo` 🆕 | Power automorphisms and conjugation in cyclotomic extensions. |
| | `DucciIIIDensity` 🆕 | Natural densities of disjoint layers with a vanishing tail bound. |
| | `DucciIIIDyadic` 🆕 | The two-adic valuation of the shift count for even lengths coprime to the prime. |
| | `DucciIIIEight` 🆕 | The length-eight spectrum and the exceptional half-turn criterion. |
| | `DucciIIIEightClasses` 🆕 | Classification at length eight for odd primes outside the class one modulo sixteen. |
| | `DucciIIIEightDistribution` 🆕 | The length-eight distribution assuming natural densities of completely split primes. |
| | `DucciIIIEightKummer` 🆕 | Independence of two real cyclotomic traces in the dyadic tower. |
| | `DucciIIIEightLayers` 🆕 | Exact layers at length eight under the complete splitting density hypothesis. |
| | `DucciIIIEightNormal` 🆕 | Normality over the rationals for the length-eight radical fields. |
| | `DucciIIIEightSize` 🆕 | Reading the length-eight shift count from two dyadic valuations. |
| | `DucciIIIEightSplit` 🆕 | Complete splitting tests and conditional densities for the length-eight tower. |
| | `DucciIIIEightTower` 🆕 | Construction, normality and degrees of dyadic fields with unequal radical indices. |
| | `DucciIIIFive` 🆕 | Length-five shift criteria over prime fields and their extensions. |
| | `DucciIIIFiveDistribution` 🆕 | The length-five distribution assuming natural densities of completely split primes. |
| | `DucciIIIFiveKummer` 🆕 | Independence of two and the golden unit in the fifth-power cyclotomic tower. |
| | `DucciIIIFiveSplit` 🆕 | Residue-field tests for complete splitting in the length-five towers. |
| | `DucciIIIFrobenius` 🆕 | An inverse shift from iterated Frobenius on the periodic part. |
| | `DucciIIIGaloisFiber` 🆕 | Radical multipliers in a Galois restriction fibre of full relative degree. |
| | `DucciIIIKummer` 🆕 | Degrees of independent radical extensions and normality in the length-five case. |
| | `DucciIIILift` 🆕 | Lifting Kummer independence through powers in the presence of roots of unity. |
| | `DucciIIIMixedKummer` 🆕 | Degrees for two independent radicals when one index divides the other. |
| | `DucciIIIResidual` 🆕 | Residual Frobenius tests and the length-five criterion. |
| | `DucciIIISeven` 🆕 | Density of primes congruent to seven modulo eight under a complete splitting hypothesis. |
| | `DucciIIISize` 🆕 | Shift counts and odd valuations for lengths coprime to the prime. |
| | `DucciIIITower` 🆕 | Length-five fields with independent cyclotomic and radical levels. |
| | `DucciIIIProjection` 🆕 | Ducci III: the projection `β ↦ β mod d` sends the realised shifts at length `n` into those at length `d ∣ n`. |
| | `DucciVProfile` 🆕 | Ducci V: the four conditions on a list of ten indices, and their reduction to covering relations of the divisor lattice. |
| | `DucciVFilas` 🆕 | Ducci V: every list satisfying the four conditions is recovered from three rows of values in `ℚ/ℤ` by the spectral rule. |
| | `DucciIVIndex` 🆕 | Ducci IV: realised shifts are the multiples of `Iₙ`, and `b ∣ n` implies `I_b ∣ Iₙ`. |
| | `DucciVUltimo` 🆕 | Ducci V: the endings of a profile: `I₉₀ = m · 2^δ · 3^ε` with `m = lcm (I₁₈, I₃₀, I₄₅)`, `δ = 1` only if `m` is odd, `ε = 1` only if `3 ∣ I₃₀` and `9 ∤ m`; profiles read as the lists satisfying the four conditions, not as realised by primes. |
| | `DucciVCount` 🆕 | Ducci V: counts of the lists of ten indices satisfying the four conditions of the classification at 90: 5022 in all; by number of endings, 2520, 1053 and 99 proper profiles (3672). Combinatorial part only: that these lists are exactly the Ducci profiles, and their densities, are not formalized here. |
| | `DucciIIIRead` 🆕 | Ducci III: the valuation of the order of an element `y` with `y^t = g^c` is `k - min(k, v_ℓ c)`, and over a finite family the maximum is `k` minus the minimum; group-theoretic core of the reading of the orders only. |
| | `DucciIIITail` 🆕 | Ducci III: in proportions, the cut of the exponents at `L` has error at most `∑ 2φ(n)/φ(ℓ^L)` (counting bound of Ducci II plus a union bound); the densities and their identification with the measure are not formalized. |
| | `DucciIIIRecurrence` 🆕 | Ducci III: if the conditional laws satisfy a geometric recurrence of ratio `ℓ^(-ρ)`, the mixture over the ball is `P(m₀) + (ℓ^(-1)/(1-ℓ^(-(ρ+1)))) (P(m₀+1)-P(m₀))`; the `ℓ`-adic derivation of the recurrence is not formalized. |
| | `DucciIIIPalUniform` 🆕 | Ducci III: a nonzero subspace of `(ZMod 2)^(2^k)` stable under the cyclic shift contains the all-ones vector, and `Φ_{2^(n+2)}(-1) = 2`; two elementary facts of the proof, not the uniformity of the dyadic vectors. |
| | `DucciIIIPalSupport` 🆕 | Ducci III: the number of realised shifts at length `2d` is at most twice that at length `d`, so in the dyadic profile `t ≤ s + 1`; necessity of the first condition only. |
| | `DucciIIIIndep` 🆕 | Ducci III: the realised shifts at length `n` form a subgroup of `ZMod n`; for pairwise coprime lengths the count at the product divides the product of the counts. The independence of the densities is not formalized. |
| | `DucciIIIModmax` 🆕 | Ducci III: for an odd composite modulus and length `2^a`, the 2-adic exponent is the maximum of the local ones, the exceptional case is global, and the number of realised shifts is the corresponding power of two. Even moduli are not formalized. |
| | `DucciIIIAsymLower` 🆕 | Ducci III: lower bound for the density of primes with the full realised shift group, assuming the Chebotarev density theorem as a hypothesis and that the density exists. The upper bound is not formalized. |
| | `DucciIIIOddPi` 🆕 | Ducci III: the kernel of the projection of the group algebra `R[G]` onto `R[G/⟨τ⟩]` is the ideal generated by `τ - 1`. The rest of the odd projection lemma is not formalized. |
| | `DucciIIIMinkowski` 🆕 | Ducci III: a number field unramified at every prime has degree one over the rationals (Minkowski), and unramifiedness at a prime descends to subfields. The independence of the densities is not formalized. |
| | `DucciIIIAsymLimits` 🆕 | Ducci III: the two elementary limits behind the density bounds: a length whose product bound is below `ε`, and a prime for which the proportion of good units exceeds `1 - ε`. The bounds themselves are not formalized. |
| | `DucciIVOdd` 🆕 | Ducci IV: `d ∣ c` implies `I_d ∣ I_c` for a family of lengths (necessity of the theorem on odd profiles); 288 candidate profiles at the divisors of 45, 56 admissible, panels 33/9/11/3; sufficiency not formalized. |
| | `DucciIVTower` 🆕 | Ducci IV: `d_j = d_1 q^{max(0,j-w)}` (LTE) and the necessity of the sizes `2^{1-ε} q^{a-j}` at a prime power and its double; total loss iff `q^a ∣ 2^{q-1} - 1`; realisation by primes not formalized. |
| | `DucciIVLocal` 🆕 | Ducci IV: the local rule computed: `g`, `c`, `R`, `T`, `h_ℓ`, `M(n)`; `R = T = 0` at 45 (`M(90) = 2`), `R = 0`, `T = 1` at 231, `M(462) = 42`, the table of sizes; that the rule gives the maximum is not formalized. |
| | `DucciIVDistribution` 🆕 | Ducci IV: the distribution relation `∏_{μ^t = 1} π(μ y) = π(y^t)` for `π(a) = 2 - a - a⁻¹` in a field with a primitive `t`-th root; the fibre forms over `U_{bt} → U_b` are not formalized. |
| | `DucciIVProp90` 🆕 | Ducci IV: the exact arithmetic of the proposition on length 90: `D_ρ` in closed form, the odd factors, `Δ - P₉₀ = 1293115/4209313680441173075314783924518912`, `1 - P₉₀/Δ ≈ 2.4576263·10⁻²⁷`, the mean of the table of classes; the identification with densities of primes is not formalized. |
| | `DucciIVCert30` 🆕 | Ducci IV: at `p = 3394404961` the strong closure holds at all five proper divisors of 30 (`I_3 = I_5 = I_6 = I_10 = I_15 = 1`, from the returns by `DucciFourier.rel`), with the four modular residues of the table; the exclusion of nontrivial shifts at 30 is proved in `DucciIVLoss30`. |
| | `DucciIVSeparate` 🆕 | Ducci IV: local pieces of the separation lemma (parity, fibre sums, `g(1)`, `g(2)`) and the table of `g` modulo 15 (the table at fifteen); general `d` by CRT not formalized. |
| | `DucciIVWitnesses18` 🆕 | Ducci IV: two witnesses at length 18 (`p = 24412249`: `I_18 = 6`; `p = 149662153`: `I_18 = 2`, both with `I_3 = I_6 = I_9 = 1`) by returns and exclusion relations; two further witnesses in extension fields not formalized. |
| | `DucciSymmetric` 🆕 | Ducci closure: Proposition on the symmetric operator W = D^2 H^-1 (constraints, shifts for h odd, first return for h even), in an abstract finite commutative group with the reversal automorphism as hypothesis. |
| | `DucciIIISaturation` 🆕 | Ducci III: if g_1, ..., g_k are nonzero algebraic integers of a number field K, the elements of K^× with some positive power in ⟨g_1, ..., g_k⟩ form finitely many classes modulo that subgroup (Northcott); hence the saturation index e is finite. The computation of the basis, the action matrices and e is not formalized. |
| | `DucciIIIModWirsing` 🆕 | Ducci III: two elementary steps of the Wirsing argument, the Gamma moment of the logarithmic weight on (0,1) and the bound sum of log(X/m) <= X. The rest of the lemma is not formalized. |
| | `DucciIIIOddLocal` 🆕 | Ducci III: the group-theoretic core of the local factor of the odd defect theorem: for an endomorphism B of R preserving a subgroup L of finite index, [R : L + B(R)] equals the order of the kernel of the induced map on R/L, and [L : L ∩ B(R)] = [R : B(R)] / [R : L + B(R)]. The duality between R/L and C_ℓ that turns this into the kernel on C_ℓ, the Galois input and the defect formula are not formalized. |
| | `DucciIIIOddCharRank` 🆕 | Ducci III: the kernel of the linear projection of k[G] onto k[G/<tau>] has dimension \|G\| - \|G\|/ord(tau). The rest of the odd character proposition is not formalized. |
| | `DucciIIIModdropMinus` 🆕 | Ducci III: in a finite cyclic group with involution z, the product z·y has odd order exactly when the 2-adic valuation of the order of y is one (the detection of E_1 by T(G^-) = 0 in the proof). The admissibility of the sets A_j and E_t (the prime-counting error term), which is the statement of the lemma, and the drop of the 2-adic order are not formalized. |
| | `DucciIIIOddInvert` 🆕 | Ducci III: N(k) = k + Σ_j max(k − c_j, 0) on k ≥ 1 determines the multiset of defects, and base-q expansions not ending in the digit q − 1 are unique; hence, assuming that the even digits sit exactly at the positions N(k) (the parity characterisation, taken as a hypothesis), the digits determine the defects. The digit formula for D_f(q) and the parity computation are not formalized. |
| | `DucciIIIPalTail` 🆕 | Ducci III: the geometric-series identities behind the tail rules of the dyadic word law, summed term by term: assuming the step rule P δ_h = 2Q^{e−h} δ_e for h > e (taken as a hypothesis), Σ_{h≥L} 2^{L−h−1} P δ_h = 2Q^{e−L+1}/(2Q−1) δ_e; and for bounded vectors δ_j, Σ_{h≥L} 2^{L−h−1} Σ_{j=c}^{h−1} Q^{j−h} δ_j = (T_L + Σ_{j=c}^{L−1} Q^{j−L+1} δ_j)/(2Q−1). The step rules, the exchange of P with the infinite sum, the laws δ_h and the marginal formulas are not formalized. |
| | `DucciIIIBoxesDual` 🆕 | Ducci III: the double orthogonal of a subgroup of (Z/m)^r, and the consequence that q times the whole group lies in L when the orthogonal of L is killed by q. The Galois part of the finite description of the image is not formalized. |
| | `DucciIIReduction` 🆕 | Ducci II. Scaling preserves the number of shifts and multiplies the index by the ramification factor. At length six the first times modulo 3 and 9 are 6 and 18 despite equal shifts. |
| | `DucciIVLoss30` 🆕 | Ducci IV. At p = 3394404961, every return at length 30 has shift divisible by 30. The five proper admissible divisors have index one. |
| | `DucciIVLines` 🆕 | Ducci IV. A single linear form avoids zero on a finite family of nonzero vectors of rank at least its size minus one in characteristic different from two. |
| | `DucciIVCharacters` 🆕 | Ducci IV. The character argument for the unique active subgroup killed by the projection, under the group and support hypotheses in the prime-order lines lemma. |
| | `DucciVSymbols` 🆕 | Ducci V. The conductor-45 cyclotomic polynomial, the nine distribution identities, reflection, nonvanishing and doubling. |
| | `DucciVGood` 🆕 | Ducci V. Common exponents of the symmetric Fourier coordinates at 6, 9, 18, 30, 45 and 90. |
| | `DucciVHeight` 🆕 | Ducci V. The local maxima and the necessary profile conditions for every prime not dividing 90, including the obstruction to one proposed list. |
| | `DucciVIFive` 🆕 | Ducci VI. The scalar 5 and the rows at the two proper lengths control the row at 30 or 90 up to a factor of two. |
| | `DucciVIHeight` 🆕 | Ducci VI. Exact ternary heights at 30 and 90 and a single modular power test for the last factor three. |
| | `DucciVIIUnits` 🆕 | Ducci VII. Prime-to-p torsion in the small cyclotomic components and the extra scalar 5 when the order-five and order-ten components are combined. |
| `Dynamics.Ducci.DucciI` | `Core` 🆕 | Ducci I: lifting step and iterated Frobenius core identity (auxiliary). |
| | `Cyc` 🆕 | Ducci I: `D^((p^f-1)p^(l-1)) = H^(-p^(l-1))` on the cyclic part of `ℤ_{p^l}^n`; `H`-closedness. |
| | `Stab` 🆕 | Ducci I: the images of `D` on tuples stabilize at `n Ω(m)` and equal the cyclic part (auxiliary). |
| | `Basic` 🆕 | Ducci I: the shifts of the basic vector `D^N e₁` generate `K`; relations on `g` versus on `K`. |
| | `CorK` 🆕 | Ducci I: the cyclic part as the kernel of the alternating sum when the modulus is coprime to the length (auxiliary). |
| | `ThmC` 🆕 | Ducci I: `D^φ(p^l) = H^((-1)^l)` for `n = 2^h`; the competing formula fails for `(4,9)`, `(4,3)`, `(4,12)`. |
| | `Clos` 🆕 | Ducci I: closure notions as relations `D^α = H^β` on the cyclic part (auxiliary). |
| | `Four` 🆕 | Ducci I: length four, parametrization of the cyclic part for odd moduli (auxiliary). |
| | `FourThm` 🆕 | Ducci I: length four, odd modulus: first return `D^(2E) = H^(E+2δ)` (auxiliary). |
| | `FourExt` 🆕 | Ducci I: length four, the exponent `E` against the order of 2 (auxiliary). |
| | `FourEven` 🆕 | Ducci I: length four, even moduli and powers of two (auxiliary). |
| | `First` 🆕 | Ducci I: for `n = 4`, `m = p^l`, `p ≡ 3 (mod 4)`: universal period `8t`, first nonidentity rotation at `2t`. |
| | `CrtGen` 🆕 | Ducci I: generalized Chinese remainder theorem for pairwise compatible, non-coprime moduli. |
| | `Crit` 🆕 | Ducci I: `D^α = H^β` on `K(ℤ_m^n)` iff it holds on each prime-power factor; CRT existence and least exponent. |
| | `Three1` 🆕 | Ducci I: length three, the formula `D^(2e) v = H^e v + ((4^e-1)/3)(Σ v)(1,1,1)` (auxiliary). |
| | `Three2` 🆕 | Ducci I: length three, the cyclic part `{u · Σ v = 0}` and the relations `D^α = H^β` by parity of `α`. |
| | `Three3` 🆕 | Ducci I: length three, divisibility of `(4^e-1)/3` and the order of 4 modulo `3u` (auxiliary). |
| | `Three4` 🆕 | Ducci I: length three, first return `D^(2w) = H^w` for `m > 2` (`D = H^2` for `m = 2`) and strong closure iff `3 ∤ w`. |
| | `Ret` 🆕 | Ducci I: the relations `D^α = H^β` on the cyclic part, the set of return exponents and the first return. |
| | `Lift1` 🆕 | Ducci I: lifting relations from level `p^l` to `p^(l+1)`; first returns at levels `p` and `p^2` (auxiliary). |
| | `Lift2` 🆕 | Ducci I: the binomial step, purity of `K` and the bridge between levels (auxiliary). |
| | `Lift3` 🆕 | Ducci I: exact lifting step and Breuer's growth of the period (auxiliary). |
| | `Lift` 🆕 | Ducci I: first return from `p` to `p^2` gains a factor `p` iff nonexceptional; for `n = 4` the exceptional primes are the Wieferich primes. |
| | `StrongLoc` 🆕 | Ducci I: local identity and local data at a prime power for the strong-closure proposition (auxiliary). |
| | `StrongArith` 🆕 | Ducci I: pairwise arithmetic of the local first returns for the strong-closure proposition (auxiliary). |
| | `Strong` 🆕 | Ducci I: strong closure and first return on `ℤ_m^n` for `m` a product of prime powers `p^l` with `p ≡ -1 (mod n)`. |
| | `FourFull` 🆕 | Ducci I: first return and closure classification in length four for every modulus. |
| `FieldTheory.Finite` | `CartierOperator` 🆕 | Over `ZMod p`, `(X d/dX)^[p−1]` kills the monomials with exponent divisible by `p` and fixes the others |
| | `OddPowerVandermonde` 🆕 | `k^(p−1)` as an indicator; residue classes in `[−m, m]` biject onto `ZMod p`; Vandermonde weights isolating a monomial; `det [l^e]_{l ≤ (p−1)/2, e odd} ≠ 0` |
| | `PolynomialCoprimality` 🆕 | The polynomial coprimality theorem: over `𝔽_q`, coprime `m`-tuples of monic polynomials of degrees `nᵢ ≥ 1` number `q^N − q^(N−m+1)`. |
| `GHUX` | `WindowNulls` 🆕 | GHU X: the real binary form of two windows has a nontrivial zero iff the discriminant inequality holds. Only this criterion is formalized, not the infinitude of indistinguishable pairs. |
| | `DipoleConverse` 🆕 | GHU X: constant `H` with vanishing sum of the `z_j` gives a vanishing dipole sum, and a counterexample shows the forward direction needs `J != 0`. The forward direction is not formalized. |
| | `CurrentTriangle` 🆕 | GHU X: three scalar inequalities for weights in `[0,1]^3` and the construction of the two-current triangle matrix with prescribed proportions. The exact description of the admissible set is not formalized. |
| | `SecantThree` 🆕 | GHU X: three intensities determine a point of the torus of pairs of unit complex numbers. The four-intensity lower bound is not formalized. |
| | `PairTest` 🆕 | GHU X: for a trace-one two-arm state with ρ and ρ^Γ positive semidefinite (PPT) and weights 0 ≤ w_k ≤ w_0 (the ordering is implicit in the paper and is an explicit hypothesis here), a single strip (i, 0) with u = \|ρ_{ii,00}\| satisfies u ≤ 1/4 and R̄ ≤ (p w_0 + (1−p) w_i)^2 (the case u = \|ρ^Γ_{ii,00}\| follows by applying it to ρ^Γ). Optimality of the bound, the multi-strip inequality and the filter violation are not formalized. |
| | `SignIdentity` 🆕 | GHU X: the sign identity used in the proof of the corollary on the ports, for a Hermitian mass matrix M (this contains the real symmetric case of the paper, not the complex symmetric Majorana case, which the paper excludes): ε v* A(x) v = w_L* P w_L − w_R* R w_R, and with R = 0 and P positive semidefinite, v* A(x) v ≥ 0 for v on the first side. None of the assertions of the corollary itself (inertia indices equal to the ranks of P and R, dependence of the zeros on the row space of D) is formalized. |
| | `Defect` 🆕 | GHU X: the linear algebra of the defect proposition. Assuming the orthonormality relation (M_D M_D* + 2 M_e M_e*)/(3G^2) + B B* = I (a hypothesis, so the complement formula is not derived), the defect Z = I − (M_D M_D* + 2 M_e M_e*)/(3G^2) equals B B*, is positive semidefinite and has rank at most the number of columns of B; conversely every positive semidefinite Z is attained with exactly rank Z columns. The derivation of the complement formula from the gauge vertex and the unitary completion are not formalized. |
| `Geometry.Euclidean` | `WolstenholmeInequality` 🆕 | Wolstenholme's inequality `2yz cos A + 2zx cos B + 2xy cos C ≤ x² + y² + z²` when `A + B + C = π`, with the defect as a sum of two squares. |
| `Geometry.Projective` | `Pappus` 🆕 | Pappus's hexagon theorem in homogeneous coordinates over any commutative ring, without non-degeneracy hypotheses (ideal-membership certificate). |
| `GroupTheory.FiniteAbelian` | `OddCharacter` 🆕 | In a finite commutative group, a character `χ` with `χ s = −1` (`s² = 1`) trivial on `H` exists iff `s ∉ H`; odd characters of `(ZMod N)ˣ` trivial on `⟨u⟩` |
| `GroupTheory.GroupAction` | `Separation` 🆕 | P. M. Neumann's separation lemma: finite (pretransitive, `#A · #B < #Ω`) and infinite (infinite orbits) versions |
| | `SeparationDichotomy` 🆕 | Averaging identity `∑_g #(gA ∩ B)`; either some `g` separates `A` from `B` or all intersections have size `1` (exact factorization; tilings of `ℤ/n`) |
| | `SectionRegular` 🆕 | `(∑_g #(gA ∩ B)) · #Ω = #A · #B · #G` for transitive actions; section-regular partitions have parts of equal size |
| | `DistinguishingNumber` 🆕 | Distinguishing colorings and numbers; the collineation group of the Fano plane has distinguishing number `4` (by `decide`) |
| | `FanoOrder` 🆕 | The collineation group of the Fano plane has order `168` (bijection with the non-collinear triples). |
| | `PolyaRedfield` 🆕 | Pólya–Redfield: `\|G\|` times the weighted count of colourings up to symmetry is the cycle index evaluated at the power sums `p_k = Σ_c w(c)^k`. |
| | `IBIS` 🆕 | The Cameron–Fon-Der-Flaass IBIS theorem: equal sizes ⟺ invariance under re-ordering ⟺ the irredundant bases form a matroid. |
| | `ChanGL` 🆕 | Melody Chan's theorem: for `F` infinite or `\|F\| > n + 1`, a two-colouring of `Fⁿ` that no non-identity invertible matrix preserves. |
| | `BoundedMovement` 🆕 | Praeger's bounded movement theorem: movement `m` forces `Ω` finite, `≤ 2m − 1` orbits of size `≤ 3m`, and `\|Ω\| ≤ 3m + t − 1`. |
| `LinearAlgebra` | `PointwiseProductSpan` 🆕 | Over an infinite field, if `V`, `W ≤ ι → K` are stable under a transitive group of signed permutations and `dim V + dim W > card ι`, the products `v * w` span `ι → K` |
| `LinearAlgebra.RationalSOS` | `Franja` 🆕 | The Lebedev 3×2 strip: a biquadratic form with real SOS length 4 that is not a sum of 4 rational squares, even with nonnegative rational weights (`Franja.real_four_squares`, `Franja.not_rational_four_squares`). |
| `LinearAlgebra.RootSystem` | `PHeight` 🆕 | In a crystallographic root pairing with a base: if `α = ∑ cᵢαᵢ` then `α^∨ = ∑ cᵢ ((αᵢ,αᵢ)/(α,α)) αᵢ^∨` for the canonical root form; hence the weighted height `∑ cᵢ (αᵢ,αᵢ)/2` equals `((α,α)/2) · ht(α^∨)` (height in the dual base), and equals `(ρ, α)` for any `ρ` with `⟨ρ, αᵢ^∨⟩ = 1`; with the two root lengths as hypothesis, Observation 13.1 of the ρ-line note (`q ∣ ht(α^∨)` forces `q ∣ ht_P(α)`, the difference is exactly the long roots with `q ∣ r·ht(α^∨)`, none when `gcd(q, r) = 1`) |
| `LinearAlgebra.Eigenspace` | `JointInvolutions` 🆕 | For two commuting involutions `P₀`, `P₁` in characteristic zero, `¼ (1 + ε₀P₀)(1 + ε₁P₁)` projects onto the joint eigenspace, of dimension `¼ [dim + ε₀ tr P₀ + ε₁ tr P₁ + ε₀ε₁ tr P₀P₁]` |
| `LinearAlgebra.Matrix` | `FinTwo` | `2×2` identities: polarized Cayley–Hamilton, `det (A + B)`, iterated commutators |
| | `Adjugate` | Diagonal entries of the adjugate are principal minors |
| | `BlockRank` 🆕 | `rank (A + B) ≤ rank A + rank B`; upper bounds for the rank of `fromBlocks A B 0 D` (imports only `Mathlib.LinearAlgebra.Matrix.Rank`; the home of the reusable `rank_fromBlocks_zero₂₁_le_card_add_rank`) |
| | `Rank` | Nullity under low-rank perturbation; block triangular lower bound `rank A + rank D ≤ rank (fromBlocks A B 0 D)` (imports `BlockRank`) |
| | `Rank.Kronecker` | `rank (A ⊗ₖ B) = rank A * rank B` over a field (general; Mathlib has no such lemma); `rank` of the `k`-th Kronecker power is `rank A ^ k`; `rank (A ⊗ₖ 1) = card p * rank A` |
| | `Charpoly.Jacobi` | Resolvent series and Jacobi's formula for the derivative of the reversed charpoly |
| | `CauchyBinet` 🆕 | The Cauchy–Binet formula `det (A B) = ∑_S det A[·, S] det B[S, ·]` |
| | `WalkCount` 🆕 | Powers of the `0-1` matrix of a decidable relation count directed walks; `tr(Mᵏ)` via cyclic products |
| | `FreeLocus` | Rank and corank lemmas for block and low-rank perturbations |
| | `FreeLocusCertificate` | Soundness of the free-locus certificate ("not flip-poly") |
| | `SchurCommuting` 🆕 | Schur's bound: commuting subspaces of `n × n` matrices over any field have dimension `≤ ⌊n²/4⌋ + 1`, attained for `n ≥ 1`. |
| | `PosSemidefRankSquares` 🆕 | A real PSD matrix of rank k is a sum of k rank-one squares, so its quadratic form is a sum of k squares of linear forms (`PosSemidefRankSquares.exists_sum_vecMulVec_self`, `PosSemidefRankSquares.quadForm_eq_sum_sq`). |
| | `SchurRank` 🆕 | Rank of a block matrix through its Schur complement, and the PSD rank certificate A ≻ 0, zero Schur complement ⇒ PSD of rank \|A\| (`Matrix.rank_fromBlocks_of_isUnit₁₁`, `Matrix.posSemidef_rank_of_schur_eq_zero`). |
| | `BiquadraticOrthogonal` 🆕 | Orthogonal change of variables in the biquadratic form P_H: P_H(x, Dy) = P_{DᵀHD}(x, y) and transport of sums of squares of bilinear forms, including signed-graph switching (`BiquadraticSOS.P_mulVec_orthogonal`, `BiquadraticSOS.sos_transport`). |
| | `IntOrthonormal` 🆕 | Integer vectors of norm one are ±e_i, and the columns of an integer matrix with AᵀA = I are signed unit vectors in distinct rows (`IntOrthonormal.eq_single_of_dotProduct_self_eq_one`, `IntOrthonormal.columns_of_transpose_mul_self`). |
| `LinearAlgebra.TwistedSchur` | `ReciprocalPairs` 🆕 | the two by two minor of a reciprocal pair of rows is a product of three binomials; the determinant of the sum of these minors is the square of the reduced determinant; a reflection with exactly two fixed pairs makes it zero |
| | `VanishingCriterion` 🆕 | the reduced determinant of the adjacent pairs of the residue classes vanishes identically over an infinite field, of any characteristic, if and only if the set of ends has a reflection symmetry whose centre is the sum of an adjacent pair |
| `Logic` | `SynapseGate` 🆕 | Decision rule of the SYNAPSE receipt: acceptance and rejection characterised, monotone under ablation, bounded impossibility for indistinguishable views (`SynapseGate.decidir_aceptada_iff`, `SynapseGate.monotonia`, `SynapseGate.indistinguibles_no_aceptan`). |
| `MachineLearning` | `TransformersCausalReference` 🆕 | Transformers part I: prefix causality of the corrected per-query gate (gate, projection, chunking); the numerical routines of the reference code are not formalized. |
| | `TransformersKVWindow` 🆕 | Transformers part I: continuous quantile [(1-f)+f N^(1-g)]^(1/(1-g)) (N^f at g = 1) of the power family and the discrete first-index quantile; large-N asymptotics not formalized. |
| | `TransformersLerchPade` 🆕 | Transformers part I: obstruction proposition (log ratio = -1 versus Pade exponent > -1; a finite cosine sum can be negative). |
| `MachineLearning.ReLU` | `MaxFive` 🆕 | Bakaev et al. (2025): `max(x₁,…,x₅)` is computed by a ReLU network with two hidden layers (refutes the `⌈log₂ n⌉` depth conjecture at n = 5). |
| `MeasureTheory` | `PappusGuldin` 🆕 | Pappus–Guldin: the solid of revolution of a measurable region `R` has volume `2π ∫_R r` (via polar coordinates). |
| | `Torricelli` 🆕 | Torricelli's trumpet: volume `π`, and with the unit cylinder the volume of the cylinder of radius `√2`; infinite cross-section and surface (on our Pappus–Guldin). |
| `MusicTheory` | `IntervalVector` 🆕 | The interval vector of a pitch-class set in `ℤ/12` is invariant under transposition and inversion |
| | `Fourier` 🆕 | The DFT of a pitch-class set as `ZMod.dft` of its indicator: interval vector = inverse transform of `‖Â‖²`, homometry iff equal power spectrum, Babbitt's hexachord theorem, common tones under inversion from `Â²`, the triple correlation separates a homometric pair, `Â` is a complete invariant |
| | `ParityA6` 🆕 | `Â(6) = #even − #odd` pitch classes, so `Â(6) = 0` iff parity balance; the frequency `m` of `ℤ/(2m)` |
| | `MTransform` 🆕 | Multiplication by a unit permutes the Fourier coefficients (`M₅` exchanges `a₁` and `a₅`); `2‖Â(1)‖² = P + Q√3` with integers read from the interval vector, ordered in `ℤ√3` |
| | `Tiling` 🆕 | `A ⊕ B = ℤ/12` iff `#A · #B = 12` and `Â A k = 0 ∨ Â B k = 0` for `k ≠ 0`, via the discrete convolution theorem |
| | `InversionDFT` 🆕 | Translations are diagonal and inversion swaps `k ↔ −k` on the characters of `ZMod N`; the blocks `span {χ_k, χ_−k}` are dihedral-invariant, irreducible for `k ≠ −k`; self-paired frequencies `{0}` / `{0, N/2}` |
| | `CycleGraphSpectrum` 🆕 | Every circulant is diagonalized by the characters with eigenvalue the DFT of its first column; the characters form a basis; spectrum `2 cos(2πk/12)` of `cycleGraph 12`; abelian Cayley graphs |
| | `CRTCharacters` 🆕 | Under `ℤ/12 ≅ ℤ/3 × ℤ/4`, `χ_k` factors through `ℤ/3` iff `k ∈ {0, 4, 8}` and through `ℤ/4` iff `k ∈ {0, 3, 6, 9}`; the axes are generated by `4` and `3`, the tritone `6` has order `2` |
| | `NeoRiemannian` 🆕 | `T/I` (`DihedralGroup 12`) acts simply transitively on the 24 triads; the centralizer of the `T/I` group in `Equiv.Perm Triad` is the `PLR` group (Crans–Fiore–Satyendra duality); voice-leading sizes of `P`, `L`, `R` |
| | `SixThirty` 🆕 | The set class 6-30: orbit of size 12, stabilizer `{T₀, T₆}`, and its dual (centralizer of the induced action) has order 12, acts simply transitively and has a dihedral presentation |
| | `TonnetzSpectrum` 🆕 | The Tonnetz adjacency matrix is symmetric and bipartite; explicit eigenvectors for `±{3, √5, 2cos(π/12), √3, 1, 2cos(5π/12)}`; `√5 < 2√2` |
| | `TritoneNormal` 🆕 | `T₆` is the only rotation of order 2 in `D₁₂`; `{T₀, T₆}` is the centre and the only normal subgroup of order 2; the reflections generate non-normal ones |
| | `TritoneFixedFourier` 🆕 | A pitch-class set is fixed by `T₆` iff its DFT vanishes at every odd frequency (the tritone character is `(−1)ᵗ`) |
| | `TonnetzCompleteness` 🆕 | The 24 eigenvectors form a basis of `ℂ^(ZMod 12 × Bool)`, so these are all the eigenvalues |
| | `DiatonicScale` 🆕 | Myhill's property for the diatonic, not for the whole-tone scale; maximal evenness; generation by fifths; the three-gap theorem in `ℤ/12`; well-formedness |
| | `Temperament` 🆕 | 3-limit regular temperament: the Pythagorean comma generates the kernel of the 12-EDO val; 5- and 7-EDO do not temper it; 12-EDO is meantone; the 5-limit kernel has rank 2 |
| | `CircleOfFifths` 🆕 | The reduction `ℤ² → ℤ/12` kills the comma: twelve fifths close the circle and generate `ℤ/12`; four fifths are a major third |
| | `MaximalEvenness` 🆕 | For strictly convex `V`, the step-gap energy `∑ V(gᵢ)` is minimized exactly by the balanced gap configurations (necessary, not sufficient, for maximal evenness) |
| | `AllPairsEvenness` 🆕 | Double summation by parts for the all-pairs energy; for every convex `V` decreasing at the top, the pentatonic, whole-tone, diatonic and octatonic sets minimize it, uniquely up to `T/I` for strict `V`; censuses by kernel `decide` on bitmasks |
| | `CyclicHuddling` 🆕 | Fourier amplitudes of subsets of `ZMod N` (identified with `ZMod.dft`): transposition, complement, arcs, threshold exchange |
| | `CyclicHuddlingGeometry` 🆕 | Huddling for every `N ≠ 0`: `‖Â(B)(1)‖ ≤ ‖Â(arc #B)(1)‖`, equality exactly for translates of the arc; every unit frequency |
| | `CyclicHuddlingClosedForm` 🆕 | `‖Â(arc m)(1)‖ = sin(πm/N)/sin(π/N)` for `1 < N`; the sharp bound and its equality case; `m ↔ N − m` |
| | `Huddling` 🆕 | Twelve-tone Huddling; through `M₅`, chains of fifths maximize `‖a₅‖` |
| | `DiatonicExtremality` 🆕 | Among 7-sets the diatonic maximizes `‖a₅‖ = 2 + √3 = sin(7π/12)/sin(π/12)` and minimizes every convex all-pairs energy; the two equality classes coincide |
| | `ComplementEnergy` 🆕 | Complement transport of symmetric pair energies; constant row sums iff complementation preserves energy gaps / minimizers |
| | `TranslationInvariantEnergy` 🆕 | Difference potentials on finite abelian groups: one scalar controls the complement correction; a hexachord and its complement have equal energy |
| | `ExtremalityConnections` 🆕 | Homometric sets have equal energies; homometry survives complementation; the pentatonic results from the diatonic by complementation |
| | `MelodicWord` 🆕 | An odd-step statistic of melodic words is antisymmetric under retrograde and invariant under repeated notes; the pitch-class DFT is order-blind |
| | `GeneralisedHexachord` 🆕 | Babbitt's common-tone theorem and the generalised hexachord theorem over `ℤ_n`: `icv(Sᶜ) − icv(S) = n − 2\|S\|` (`n/2 − \|S\|` at the tritone), for every `n`. |
| `NumberTheory` | `DedekindSum` 🆕 | Dedekind sums via the sawtooth: reciprocity `s(h,k) + s(k,h) = (h² + k² + 1)/(12hk) − 1/4`, `s(h⁻¹, k) = s(h, k)`, the distribution relation, and the prime case of the Petersson–Knopp identity |
| | `FermatQuotient` 🆕 | Shift rule for the Fermat quotient: `q(l + p t) ≡ q(l) − t/l (mod p)` |
| | `OrderOfTwo` 🆕 | For `p ≥ 5`: some odd `j ≤ p − 4` has `2^j = 1` or some even `j ≤ p − 3` has `2^j = −1` iff `ord_p(2) ≢ 2 (mod 4)` |
| | `Wolstenholme` 🆕 | Wolstenholme's theorem: `C(2p - 1, p - 1) ≡ 1 (mod p³)` for primes `p ≥ 5`, with the harmonic lemma in `ZMod (p²)`. |
| | `LegendreSieve` 🆕 | Legendre's sieve: `π(x) - π(√x) + 1 = Σ_{d ∣ P(√x)} μ(d) ⌊x/d⌋`, from the exact Möbius count of integers coprime to `P`. |
| | `Willans` 🆕 | Willans' formula for the `n`-th prime, from Wilson's theorem and Bertrand's postulate. |
| | `UnitsArithmeticProgression` 🆕 | Anderson–Cameron–Preece: `(ℤ/p)ˣ = ⟨x⟩ × ⟨x+k⟩ × ⟨x+2k⟩` with orders `{2, 3, m}` (`p = 6m+1`) iff `m ≡ 1, 5 (mod 6)` and a root of `X² + 3X + 3` satisfies one of three order conditions. |
| `NumberTheory.ArithmeticFunction` | `DivisorTotient` 🆕 | The Dirichlet identity `Σ_{d ∣ n} τ(d) φ(n/d) = σ(n)` (`τ ∗ φ = σ`). |
| | `OeisA063880` 🆕 | A063880 (partial): `σ(n) = 2σ*(n)` forces an odd prime with exponent `≡ 3 (mod 4)`; the open statements (`≡ 108 mod 216`, unique primitive) remain open. |
| | `Untouchable` 🆕 | 2 and 5 are untouchable (no `n` has aliquot sum 2 or 5); hence `σ(x) mod x = 5` forces `σ(x) ≥ 2x + 5` (the case `σ(x) = x + 5` of the open OEIS A076495 `a(5) = 0`). |
| `NumberTheory.BinaryQuadraticForm` | `ZagierWindmillFarey` 🆕 | Zagier's windmill is folded Farey reduction: reading `(x,y,z)` as `[y,x,−z]`, `ω ∘ τ` is one Farey step followed by the mirror; orbits are folded Farey cycles; certified cases n = 21, 229, 257, 401. |
| `NumberTheory.Cyclotomic` | `ParityBounds` 🆕 | Cyclotomic polynomials: Φ_n(x) versus 1 by the parity of ω(n), and palindromy of Φ_n (Jameson, Prop. 1.20 and 1.3). |
| `NumberTheory.DirichletCharacter` | `AbelZero` 🆕 | For a primitive `χ` modulo odd `N`: `∑_c χ⁻¹(c) U(ζ^c) = 2 τ (1 − χ(2)) B_{1,χ}`, `U(Z) = 2Z/(Z² − 1)`, by finite Fourier analysis |
| `NumberTheory.Euclid` | `Lame` 🆕 | Lamé's theorem: Euclid's algorithm on `(x, y)` takes `n` steps with `F_{n+1} ≤ y`, so at most five per decimal digit of `y`. |
| `NumberTheory.Fibonacci` | `FibLegendre` 🆕 | Fibonacci numbers at primes: `F(p) ≡ (5/p) (mod p)` (Frobenius on the Fibonacci matrix and Euler's criterion). |
| | `Pisano` 🆕 | Fibonacci modulo `m`: the zeros recur with period `d(m)` (`m ∣ Fₙ ↔ d ∣ n`), the sequence is periodic, and every period is even for `m > 2`. |
| | `SumDivisibility` 🆕 | Flynn-Connolly (2025): infinitely many odd `k` divide `F_1 + ⋯ + F_k` (closes two `theorem_wanted` of atlas-lean). |
| `NumberTheory.MahlerBasis` | `FiniteMahlerBasis` 🆕 | The functions `x ↦ C(x.val, i)`, `i < N`, are a basis of `ZMod N → K` |
| | `ParityAndKernel` 🆕 | An even Mahler expansion with vanishing even coefficients is zero; the kernel of `Δ^r` on `ZMod (p^b) → K` (`char K = p`) is spanned by `C(x, i)`, `i < r` |
| | `LogarithmChange` 🆕 | `q ↦ q ∘ F` and `q ↦ q ∘ F⁻¹`, `F(z) = ((1+p)^z − 1)/p`, are unitriangular in the Mahler basis of `ℤ/p^t → k` |
| | `EvenFunctions` 🆕 | For an even Mahler expansion and odd `k`: `2 c_k = ∑_{i>k} (−1)^i C(i−1, i−k) c_i` |
| | `RankProfile` 🆕 | The arithmetic of the rank profile of Mahler matrices modulo `p` (seed rows, `k*`, rank), given the criterion as a hypothesis |
| `NumberTheory.NumberField.InvariantOrders` | `Saturation` 🆕 | For an order `M ⊇ ℤ[α]` of a quartic field (in coordinates `ℚ⁴`): `ℤ + ℤα + ℤα²` is saturated in `M` iff `M/ℤ[α]` is cyclic |
| | `TriangularBasis` 🆕 | From a triangular basis `ω_k = (αᵏ + P_k(α))/d_k`: `M/ℤ[α] ≅ ℤ/d₁ × ℤ/d₂ × ℤ/d₃`, `d₂ = [A ∩ V₂ : L₂]`, five equivalent conditions, the clause modulo `p` |
| | `BiquadraticIdentities` 🆕 | Louboutin's `T, U, V, W` for a biquadratic quartic: factorisation, twelve certificates and Cramer's rule, resolvent, `4 × 4` determinant forms |
| | `BiquadraticModel` 🆕 | Louboutin's Conjecture 6.1: `ℤ[α]` is Galois-invariant iff `Δ` divides `T, U, V, W`; `gcd(T, U, V, W) = abs θ` |
| | `CubicParity` 🆕 | `M³ = ±1`, `M ≠ ±1`, `F ∘ M = ±F` for the binary cubic form force `c` and `a + b` odd; a Möbius unit lemma |
| | `CyclicPrimeBezout` 🆕 | Bézout certificates for `Φ₅`, `Φ₇` against `(1+t)^ℓ ∓ 1` (`11`, `58`, `86`) and the congruence step for cyclic fields of prime degree |
| | `Discriminant` 🆕 | Biquadratic case: `disc A = g²`, `[A : ℤ[α]] = abs Δ / g`, `d₁ = 1`, the invariant factors `d₂ = m₀/h₀`, `d₃ = I h₀/m₀` |
| | `IndexLemmas` 🆕 | `det[γ_i(ω_l)] ∈ ℤ`; `det[γ_i(∑ m_lk αᵏ)] = Vand · det m`; the cyclic quartic identities `U² + Y² = N² Q₂` and two discriminant identities |
| | `ConjugatePowers` 🆕 | Cyclic prime degree: ratios of differences of conjugates are units; `ℤ[conj αᵏ] ≠ ℤ[conj α]` for `k ≥ 2` under a valuation condition; `ℤ[conj εᵏ] = ℤ[ζ₅]` for `5 ∤ k` |
| | `IndexFormula` 🆕 | For both Galois groups: `[A : ℤ[α]] = J L²/H`, `disc A = D_α (H/(J L²))²`, `d₁ = 1`, `d₂ = LG/H`, `d₃ = JL/G`, `A ∩ (ℚ + ℚα) = ℤ + ℤα` |
| `NumberTheory.NumericalSemigroup` | `GenusBound` 🆕 | A numerical semigroup generated in degrees `≤ D` has genus `g` with `2g ≤ (D − 1)(D − 2)`, equality only for `⟨D − 1, D⟩` |
| | `GapBound` 🆕 | The `i`-th gap of a numerical semigroup is at most `2i − 1` (`s ↦ g − s` injects elements below a gap into gaps); every gap is `≤ 2δ − 1`; with the generating rule of Part I, `δ ≥ 2 ↔ M₂ M₃ = 0` |
| | `GenusThree` 🆕 | The numerical semigroups of genus `3` have gap sets `{1,2,3}`, `{1,2,4}`, `{1,2,5}` or `{1,3,5}` (`⟨4,5,6,7⟩`, `⟨3,5,7⟩`, `⟨3,4⟩`, `⟨2,7⟩`) |
| | `FourMoments` 🆕 | Proposition prop:n4 of Part II: no numerical semigroup S_T from a centred four-element spectrum with trivial stabiliser has genus 2 (Newton cascade M_2 = 0 => M_5 = 0). |
| | `FamilyMoments` 🆕 | Odd power-sum moments M_3, M_5, M_7 of the half-system T_k in F_p (Part II, prop:familia). |
| | `HalfSystems` 🆕 | Vanishing even moments characterise Gauss's half-systems, also for sets that contain `0`; a half-system has `(q − 1)/2` elements |
| `NumberTheory.PrescribedMoments` | `Biquanimous` 🆕 | Every 4-part partition of `n ≥ 3` splits into two halves of equal sum iff `n ∈ {3, 4, 6}`; counts of signed zero sums |
| | `CubicModels` 🆕 | Nodes of the Cayley and Segre cubics; Newton's identities for `e₁ = e₃ = 0`; `(p−1)/2` and `(p−1)(p−3)/8` subsets of `ZMod p` of size 3 and 4 with both moments zero |
| | `DegreeCount` 🆕 | `#{(a, b) ∣ 2a + 3b = k} = ⌊k/6⌋ + 1 − [k ≡ 1 mod 6]`; for `k ≥ 3` it is `1` iff `k ∈ {3, 4, 5, 7}` |
| | `NewtonWaring` 🆕 | Waring's formula for the power sums of `x + y + z = 0`, and the count of monomials: `⌊k/6⌋ + 1 − [k ≡ 1 mod 6]`, none missing |
| | `ColumnThree` 🆕 | Number of `3`-subsets of `𝔽_p` with `∑ t = ∑ t^k = 0`: formula for every `k` and `p > 3`, and the closed forms for `k = 4, 5, 6` |
| | `ModularDimension` 🆕 | `dim M_{2k}(SL₂(ℤ)) = #{(a, b) ∣ 2a + 3b = k}`; for `k ≥ 3` it is `1` iff `k ∈ {3, 4, 5, 7}` |
| `NumberTheory.Residues` | `ConsecutiveQuadratic` 🆕 | Erdős Problem 436: `Λ(2, 2) = 9`, runs of two quadratic residues (Lehmer–Lehmer 1962; closes a `sorry` of formal-conjectures). |
| `NumberTheory.SymplecticCharacterOrders` | `Arithmetic` 🆕 | When `p ∣ ∑_{j≤m} j²` (`p ≥ 5`, `3`, `2`), the cases `q = p, 25, 27`; half period and doubling of the column lattices |
| | `Multipliers` 🆕 | The rank of `[½(s(ℓu⁻¹c) − s(u⁻¹c))]` is `d − δ_ℓ`, given the rank of `[s(u⁻¹c)]` |
| | `Segments` 🆕 | Amiot's lemma (an interval of `ℤ/n` is not stable under a unit `≢ ±1`); `#{j ≤ m : j ≡ ±c}` is stable under a unit `≢ ±1` iff `n` divides `2m`, `2m+1` or `2m+2` |
| | `IntegralPoints` 🆕 | The spectrum `{±1, …, ±m}` of `g_{1/q}` in `Sp(2m)` is stable under every unit of `ZMod q` iff `q ∣ 2m`, `q ∣ 2m+1`, `q ∣ 2m+2`, or `q = 6` and `m ≡ 1 (mod 3)`; for a multiset of `q`-th roots of unity, all elementary symmetric functions are integers iff it is Galois-stable; together, Theorem 5.1 of the note at the level of the spectrum (the step from characters of `Sp(2m)` to the elementary symmetric functions is not formalized) |
| | `SupportAndIndex` 🆕 | Closed form of `S(c) = ∑_{j≡c} j − ∑_{j≡−c} j`; the arithmetic of the support of the conductor and of the index |
| | `LinearCoefficient` 🆕 | Constant and linear parts of `e_k(2 + x_1, …, 2 + x_m)`, polynomial and `MvPolynomial` forms |
| `NumberTheory.WeightedCharacterSums` | `DigitRecursion` 🆕 | For `χ` completely multiplicative and periodic off the multiples of `q`, `S(m) = ∑_{n≤m} n χ(n)` satisfies `S(qk + r) = s q S(k) + k(T_q + q C(r)) + T(r)`; zeros propagate along base-`q` digits; complete sequences and their pairs version (names `SegmentoII.*` as cited by the paper's blueprint) |
| | `DigitCorollaries` 🆕 | The digit recursion over any commutative ring; families of zeros of `S`, digit blocks, the identities `4χ(2)T = 2(1 − χ(2))T_f` and `fχ(2)C = (1 − 2χ(2))T_f`, the case `χ(2) = 1` |
| | `WeightedHalfSum` 🆕 | For an odd Dirichlet character modulo odd `f`: `∑_{c ≤ (f−1)/2} c χ(c) = (f/2) B_{1,χ} (χ(2)⁻¹ − 1)` and the unweighted twin |
| | `SubsetSumsAndRows` 🆕 | Growth of intervals of subset sums; `∑_{c≤m} c ε(c) ≡ (n² − 1)/8 (mod 2)` for signs `ε`, so it vanishes only if `(2/n) = 1` |
| | `NoZeros` 🆕 | `∑_{n≤m} n (n/q) ≠ 0` for all `m ≥ 1` when `q = 179, 227` (the symbol extended completely multiplicatively with `χ(q) = 1`): a finite certificate checked by `decide +kernel` |
| `NumberTheory.Zsqrtd` | `GaussianMoatLine` 🆕 | Gethner–Wagon–Wick: every line through two Gaussian integers contains points arbitrarily far from all Gaussian primes (CRT with split primes). |
| `Physics` | `QSLMultilevel` 🆕 | QSL: multilevel lower bound T >= pi/Omega, the fidelity version and \|U10\| <= sin(Omega T/2) from the two amplitude equations, for drives with a0 differentiable everywhere (e.g. continuous u, d); piecewise-constant drives, \|U01\|, the arcsin bound and numerical rows not formalized. |
| | `RelayReciprocity` 🆕 | Relay floors: no-jump reciprocity <A\|U_rev\|B> = <B\|U\|A> for piecewise constant pulses with diagonal loss; dephasing, coherence lemma and admissibility not formalized. |
| `Physics.GHUX` | `ActivaAssembly` 🆕 | Conditional assembly of `th:activa` (GHU X, T10). |
| | `ActivaMaster` 🆕 | `th:activa` (T10): consequences of `MasterBound`. |
| | `ActivaStatement` 🆕 | Statement of `th:activa` (GHU X, T10): eight active moments. |
| | `AnalyticMinor` 🆕 | Vanishing order of a minor with saturated support. |
| | `Angle` 🆕 | Angle between two projections of equal rank. |
| | `Angular` 🆕 | Angular bound for the neutrino exchange rate. |
| | `BandBox` 🆕 | Inequalities for the coefficients of the ring with two insertions. |
| | `BandCalculus` 🆕 | Derivatives and order of the level equation. |
| | `BandPair` 🆕 | Order of poles and zeros of the two factors. |
| | `BandPhase` 🆕 | Internal phase, number of roots and optimality. |
| | `BandProfile` 🆕 | Multiset of orders and nondegenerate extrema. |
| | `BandRegions` 🆕 | Separation of the branches and existence of extrema. |
| | `BandSign` 🆕 | Signs and derivatives of the ratio of cubics. |
| | `BoundaryChoice` 🆕 | Realization with local kernels and lepton bound. |
| | `BoundaryMass` 🆕 | Determinant and norm of the projected masses. |
| | `BoundaryProfile` 🆕 | Ranks of the two projections and normalized spectrum. |
| | `BoundarySpace` 🆕 | Local kernels and normalized projections. |
| | `Cayley` 🆕 | Sharp bound for the two Cayley components. |
| | `Channel` 🆕 | Coefficients of an active channel. |
| | `Chords` 🆕 | Unoriented chords and projective directions. |
| | `Columns` 🆕 | Singular columns, projectors and finite selection. |
| | `CondicionDeriv` 🆕 | Lower bound for the derivative of a product of separated linear factors (GHU X, T7). |
| | `CondicionHolder` 🆕 | Hölder pieces of `th:condicion` (GHU X, T7). |
| | `CondicionHolderMass` 🆕 | `O(m²)` when varying only `m` from `m = 0` (GHU X, T7, H3). |
| | `CondicionLower` 🆕 | Lower bound of `th:condicion` (GHU X, T7, H2): from the rational data to the masses. |
| | `CondicionMasses` 🆕 | Ordered masses and coefficients (GHU X, T7). |
| | `CondicionPerturb` 🆕 | The masses depend in a Lipschitz way on the coefficients (GHU X, T7). |
| | `CondicionRational` 🆕 | Rational part of the lower bound of `th:condicion` (GHU X, T7). |
| | `CondicionRoots` 🆕 | Physical characteristic polynomial and its roots (GHU X, T7). |
| | `CondicionStatement` 🆕 | Statement of `th:condicion` (GHU X, T7): cubic conditioning near the symmetry. |
| | `CondicionUpperAlg` 🆕 | Algebraic steps of the upper bound of `th:condicion` (GHU X, T7, H1). |
| | `Cone` 🆕 | Bi-Lipschitz criterion via the closed cone of directions. |
| | `Controls` 🆕 | Exact controls of the grouping and of the arc. |
| | `Dilation` 🆕 | Rational dilation of a real arrow. |
| | `Directions` 🆕 | Two directions in the moments of the squared masses. |
| | `EigenGram` 🆕 | Eigenvalues, Gram bounds and double multiplicity. |
| | `Endpoints` 🆕 | Necessity of the endpoints of the singular spectrum. |
| | `Envelope` 🆕 | Envelope with a given Takagi factorization. |
| | `FarAbsorb` 🆕 | Absorption of the error of the far windows. |
| | `FarCoefficient` 🆕 | Divided differences without minimal separation. |
| | `FarError` 🆕 | Uniform error of a divided difference. |
| | `FarMean` 🆕 | Mean value of a window of positive measure. |
| | `FarRolle` 🆕 | Repeated Rolle for divided differences. |
| | `FarStability` 🆕 | Bound for recovering eight moments with far readings. |
| | `FarWeights` 🆕 | Exact weights and scale of the far readings. |
| | `Flavours` 🆕 | Three triangles from the mixing rows. |
| | `FoldAdjust` 🆕 | Triangular adjustment of the positive insertions. |
| | `FoldBranch` 🆕 | Physical parameters for the secant. |
| | `FoldContinuous` 🆕 | Continuity of the secant including the fiber at step zero. |
| | `FoldCross` 🆕 | From the secant to an exact coincidence. |
| | `FoldDiff` 🆕 | Fifth moment, difference without singularity. |
| | `FoldMatch` 🆕 | Criterion for the seven readings to coincide. |
| | `FoldMoments` 🆕 | Dependence of the sixth and seventh moments on the insertions. |
| | `FoldOpen` 🆕 | Persistence of the interior of the box. |
| | `FoldPrefix` 🆕 | Two interior parameters with seven equal moments. |
| | `FoldQuadratic` 🆕 | Branch of the quadratic and sign change. |
| | `FoldRead` 🆕 | The three moments of the fold geometry. |
| | `FoldRegular` 🆕 | Continuity of the matrix readings without insertions. |
| | `FoldSecant` 🆕 | Secant in the ring geometry. |
| | `FoldSevenPair` 🆕 | Seven equal moments inside the T12 subbox. |
| | `FoldTail` 🆕 | Three variable positions in the seventh row. |
| | `Grading` 🆕 | Grading identity and bilinear estimate. |
| | `GraphSpectrum` 🆕 | Equivalence with the Gram form and prescribed eigenvalues. |
| | `Grouped` 🆕 | Loss when grouping spectral lines. |
| | `Horn` 🆕 | Multiplicative converse in order three. |
| | `Improper` 🆕 | Improper integral of the active block. |
| | `Integrated` 🆕 | Kernel of the integrated response and phase remainder. |
| | `InverseLipschitz` 🆕 | Lipschitz inverse of a full-rank injection on a compact set. |
| | `Inversion` 🆕 | Inversion of the filter at one and two transfers. |
| | `Kinematic` 🆕 | Maximum of the kinematic factor in the physical region. |
| | `KinematicBound` 🆕 | Rational enclosure of the kinematic maximum. |
| | `Krylov` 🆕 | Equivalence of samples and Krylov moments. |
| | `KrylovBridge` 🆕 | Free factorization and observability of the network. |
| | `Levi` 🆕 | The two sectors of SU(4) in Gelfand–Tsetlin coordinates. |
| | `Light` 🆕 | Selection of light columns by spectral separation. |
| | `LoopBenchmark` 🆕 | Cancellations of the nominal electron amplitude. |
| | `LoopCol1` 🆕 | Active column of copy 1. |
| | `LoopCol2` 🆕 | Active column of copy 2. |
| | `LoopCol3` 🆕 | Active column of copy 3. |
| | `LoopFiber` 🆕 | Closure of the triangle of phases. |
| | `LoopGrowth` 🆕 | Numerator of the derivative of the cosine ratio. |
| | `LoopHorner` 🆕 | Horner bounds with integers for the nominal point. |
| | `LoopLift` 🆕 | The two projections and their angular lifts. |
| | `LoopMatrix` 🆕 | Integer matrix of the three nominal rings. |
| | `LoopNominal` 🆕 | Integer coordinates of the nominal point. |
| | `LoopOrder` 🆕 | From the integer certificate to strict monotonicity. |
| | `LoopRegions` 🆕 | Separation of the five transfer sectors. |
| | `LoopSolve` 🆕 | Certificate of the active column of the resolvent. |
| | `LoopTheorem` 🆕 | Two loops at the nominal point. |
| | `LoopWindows` 🆕 | Two windows of triangles and no outer zero. |
| | `Middle` 🆕 | Criterion for three ordered positive ratios. |
| | `Minors` 🆕 | Complementary minors and diagonals with finite support. |
| | `Monotonicity` 🆕 | Limit and average of the filter. |
| | `MuestrasAbstract` 🆕 | Abstract assembly of `th:muestras` (GHU X, T12). |
| | `MuestrasBridge` 🆕 | `Bridge mmin` from premises on the matrix (GHU X, T12). |
| | `MuestrasCompact` 🆕 | Bounds by compactness (GHU X, T12, premise H2). |
| | `MuestrasDeriv` 🆕 | H2 of T12: `DerivBound` (GHU X). |
| | `MuestrasDerivE` 🆕 | Explicit derivatives of `Gfun` and their joint regularity (GHU X, T12, premise H2). |
| | `MuestrasDesign` 🆕 | Dilation of a design of readings (GHU X, T12, `th:muestras`). |
| | `MuestrasEven` 🆕 | H2 of T12, abstract part: even functions are Lipschitz in `hh^T`. |
| | `MuestrasFinal` 🆕 | Assembly of `th:muestras` under the premises of the bridge (GHU X, T12). |
| | `MuestrasLip` 🆕 | H2 of T12 (reduction): an observable even in `h = (α,β)` is Lipschitz in `(γ, hh^T)`. |
| | `MuestrasLower` 🆕 | Lower bound under dilation and design constants (GHU X, T12). |
| | `MuestrasModel` 🆕 | H1 of T12: `G(x) = K(1/x)/x`, smoothness and link (GHU X). |
| | `MuestrasMoments` 🆕 | Moment identity of T12: `∂ₓ^k G(0)/k! = (-1)^k M_{k+1}` (GHU X). |
| | `MuestrasParity` 🆕 | Parity `G(α,β) = G(-α,-β)` (GHU X, T12, premise H2). |
| | `MuestrasSmooth` 🆕 | Joint regularity of `∂ₓᵏ G` in `(γ, h, x)` (GHU X, T12, premise H2). |
| | `MuestrasStatement` 🆕 | Statement of `th:muestras` (GHU X, T12): eight far windows. |
| | `MuestrasWindow` 🆕 | Reading windows and designs (GHU X, T12, `th:muestras`). |
| | `PesoAlgebra` 🆕 | Difference identities of the appendix of `lem:peso` (GHU X, T8). |
| | `PesoBounds` 🆕 | Bounds on the means of two points of the box (GHU X, T8). |
| | `PesoBox` 🆕 | From the box `Box` to the numerical hypotheses of the margins (GHU X, T8). |
| | `PesoDefs` 🆕 | Definitions of `lem:peso` and `th:peso` (GHU X, T8). |
| | `PesoDet` 🆕 | Determinant of the 2×2 system of `lem:peso` between two points of the box (GHU X, T8). |
| | `PesoDet2` 🆕 | Bounds on `ω` and `ΔH` between two points of the box (GHU X, T8). |
| | `PesoDet3` 🆕 | `XZ + YW > 0.1` and vanishing of `δ, ω` between two points of the box (GHU X, T8). |
| | `PesoDet4` 🆕 | `XZ + YW > 0.1` and vanishing of `δ, ω` between two points of the box (GHU X, T8). |
| | `PesoDual1` 🆕 | `th:peso` (2), generic data map over an `ℝ`-algebra (GHU X, T8). |
| | `PesoDual10` 🆕 | `th:peso` (2), kernel of the differential: case `α = β = 0` (GHU X, T8). |
| | `PesoDual2` 🆕 | `th:peso` (2), link with `Parameters` (GHU X, T8). |
| | `PesoDual3` 🆕 | `th:peso` (2), naturality and derivative by dual numbers (GHU X, T8). |
| | `PesoDual4` 🆕 | `th:peso` (2), reading identities over a commutative ring (GHU X, T8). |
| | `PesoDual5` 🆕 | `th:peso` (2), kernel of the differential at `S > 0` (GHU X, T8). |
| | `PesoDual6` 🆕 | `th:peso` (2), `S > 0`: scale (GHU X, T8). |
| | `PesoDual7` 🆕 | `th:peso` (2), `S > 0`: centre and insertions (GHU X, T8). |
| | `PesoDual8` 🆕 | `th:peso` (2), kernel of the differential: case `S > 0` (GHU X, T8). |
| | `PesoDual9` 🆕 | `th:peso` (2), kernel of the differential: face `α + β = 0` (GHU X, T8). |
| | `PesoInj` 🆕 | Injectivity of `phi` on `ConsBox` (GHU X, T8). |
| | `PesoInjPos` 🆕 | `th:peso` (2), case `S = α+β > 0` (GHU X, T8). |
| | `PesoLem` 🆕 | `lem:peso` complete (GHU X, T8). |
| | `PesoLink` 🆕 | Link between `phi` and the centred coefficients `C_i` (GHU X, T8). |
| | `PesoLip` 🆕 | `th:peso` (1), global Lipschitz inverse (GHU X, T8). |
| | `PesoLip2` 🆕 | `th:peso` (1), global Lipschitz inverse: assembly (GHU X, T8). |
| | `PesoLip3` 🆕 | `th:peso` (2), global Lipschitz inverse with insertions (GHU X, T8). |
| | `PesoLip4` 🆕 | `th:peso` (2), global Lipschitz inverse with insertions: assembly (GHU X, T8). |
| | `PesoLipChain` 🆕 | Newton with bounds: from the sums `s_k` to the coefficients `e_k` (GHU X, T8). |
| | `PesoMargins` 🆕 | Margins of the appendix of `lem:peso` (GHU X, T8). |
| | `PesoMeans` 🆕 | Means of two points `ptOf` and their bounds (GHU X, T8). |
| | `PesoMin1` 🆕 | `th:peso` (1), minimality of the first prefix, conditional on the domain bridge (GHU X, T8). |
| | `PesoNewtonR` 🆕 | Real Newton for the conservative case (GHU X, T8). |
| | `PesoRank` 🆕 | Second part of `lem:peso`: rank five of the differential (GHU X, T8). |
| | `PesoStatement` 🆕 | Statements of `lem:peso` and `th:peso` (GHU X, T8). |
| | `PesoSys` 🆕 | From the relations `ΔC_i` to the formulas for `Δg`, `ΔI` and the second row (GHU X, T8). |
| | `PesoTan` 🆕 | Kernel vectors of the differential of `phi` at `H = 1` (GHU X, T8). |
| | `PesoTanCore` 🆕 | Tangent version of the 2×2 system of `lem:peso` (GHU X, T8). |
| | `PesoThm1` 🆕 | `th:peso` (1), determination (GHU X, T8). |
| | `PesoThm2Closed` 🆕 | `th:peso` (2), determination with insertions (GHU X, T8). |
| | `PesoTraces` 🆕 | From the prefix of even power sums to the data of `phi` (GHU X, T8). |
| | `Phase` 🆕 | Global recovery of two Majorana phases by polarization. |
| | `Plane` 🆕 | Explicit rotation of two singular values. |
| | `PlaneLifts` 🆕 | Two rotations and a triangular block of order three. |
| | `PlaneOrder` 🆕 | Change of order and phase of the singular values. |
| | `ProbeBaseline7` 🆕 | Reference moments of order 14. |
| | `ProbeBaseline8` 🆕 | Reference moments of order 16. |
| | `ProbeCost` 🆕 | Uniform control of normalized observables. |
| | `ProbeDataCost` 🆕 | Uniform inversion bound from the physical data. |
| | `ProbeEven` 🆕 | Control of coefficients and recovery of the two insertions. |
| | `ProbeEvenPhysical` 🆕 | Even corrections with and without the Majorana sources. |
| | `ProbeGeometry` 🆕 | Secant of the geometry with the crossed reading. |
| | `ProbeGeometryCost` 🆕 | Control of the five geometric readings. |
| | `ProbeIdentGeometry` 🆕 | Uniqueness of the geometry with physical measurements. |
| | `ProbeIdentify` 🆕 | Injectivity of the probe on the physical box. |
| | `ProbeIdentifySigned` 🆕 | Injectivity of the probe with the odd readings. |
| | `ProbeInverse` 🆕 | Inversion with normalized data of the probe. |
| | `ProbeLower` 🆕 | Example forcing the inverse quadratic cost. |
| | `ProbeMeasure` 🆕 | Physical observables and reduced coordinates of the probe. |
| | `ProbeMoments` 🆕 | First moments of the portal. |
| | `ProbeNormalize` 🆕 | Cost of normalizing by the active portal. |
| | `ProbeOdd` 🆕 | Reconstruction with the two odd readings. |
| | `ProbeOddPhysical` 🆕 | The odd moments eleven and thirteen. |
| | `ProbeOptimal` 🆕 | Norms of the exterior product and optimal order of the inversion. |
| | `ProbePhysical` 🆕 | The probe and the first moment of the physical matrix. |
| | `ProbePoint` 🆕 | The box and the two rank-one corrections. |
| | `ProbeRead` 🆕 | Recovery of the geometry from crossed data. |
| | `ProbeReference` 🆕 | Variation of the normalized reference moments. |
| | `ProbeSecant` 🆕 | Admissible secants of the two breaking parameters. |
| | `ProbeSignedCost` 🆕 | Stability of the probe with the odd readings. |
| | `ProbeStability` 🆕 | Global stability of the seven even observables. |
| | `ProbeVaries` 🆕 | Variation of observables with respect to a cost. |
| | `ProbeWalks` 🆕 | Exact projection up to the eighth power moment. |
| | `ProbeWalks56` 🆕 | Active powers of orders 5 and 6. |
| | `ProbeWalks78` 🆕 | Active powers of orders 7 and 8. |
| | `Propagator` 🆕 | From the physical propagator to the signed minors. |
| | `Radiative` 🆕 | Sign of the correction by one source. |
| | `Rank` 🆕 | Rank of the integrated correction and Krylov matrix. |
| | `RayCubic` 🆕 | Cubic factorization and lengths of the three lines. |
| | `Rays` 🆕 | Count by three lines and sign test. |
| | `Readings` 🆕 | Real kernel of four intensities on two windows. |
| | `Relative` 🆕 | Inversion without absolute scale. |
| | `Residual` 🆕 | How much breaking of X suffices to annul the character defect. |
| | `Resolvent` 🆕 | From the mass block to the measured response. |
| | `ResolventSamples` 🆕 | Residues of the resolvent and distinct samples. |
| | `RingBridge` 🆕 | Identity of the ring propagator with two insertions. |
| | `RingMatrix` 🆕 | The four determinants of the ring from its edges. |
| | `RingWitness` 🆕 | Radiative signs in the five-site ring. |
| | `RingZeros` 🆕 | Disjoint zeros and sign order of the ring copies. |
| | `RootPerturbation` 🆕 | Quantitative perturbation of simple roots. |
| | `Secant` 🆕 | Secant and tangent directions of the phase torus. |
| | `Sector` 🆕 | Open half-plane, inversion and compression. |
| | `SectorCore` 🆕 | Compression of sources by Woodbury and Schur complement. |
| | `SectorPhysical` 🆕 | From the block with phase to the physical propagator. |
| | `SectorSites` 🆕 | Conservative network by site signs. |
| | `SectorWitness` 🆕 | Single-channel counterexample for every list without half-plane. |
| | `Separation` 🆕 | Separation of the origin and construction of cancellation weights. |
| | `Shift` 🆕 | Normal resolvent and loss when separating the active component. |
| | `SieteAlgebra` 🆕 | Algebra of differences of `th:siete` (GHU X, T9). |
| | `SieteBridge` 🆕 | Bridge of the traces with the normalized formulas (GHU X, T9, gap H2). |
| | `SieteChain` 🆕 | Chain rules for `W` and `Yf` (GHU X, T9, gap H4(c)). |
| | `SieteCore` 🆕 | Real core of `th:siete` (GHU X, T9). |
| | `SieteDeriv` 🆕 | Injectivity of the derivative of `dataMap` (GHU X, T9, gap H4(b,c)). |
| | `SieteDirec` 🆕 | Directional derivatives of the seven data (GHU X, T9, gap H4(c)). |
| | `SieteDirec2` 🆕 | Kernel of the derivative, real part (GHU X, T9, gap H4(c)). |
| | `SieteFinal` 🆕 | `th:siete` (GHU X, T9): faithful statements and proofs. |
| | `SieteInf` 🆕 | Infinitesimal core of `th:siete` (GHU X, T9, gap H4(c)). |
| | `SieteKernel` 🆕 | Kernel vector of the derivative of `dataMap` (GHU X, T9, gap H4(c)). |
| | `SieteLipschitz` 🆕 | Lipschitz inverse of `th:siete` by compactness (GHU X, T9, gap H4). |
| | `SieteMVT` 🆕 | Mean value of `W` along the segment (GHU X, T9, gap H3). |
| | `SieteMain` 🆕 | Assembly of `siete_injective` (GHU X, T9). |
| | `SieteMargins` 🆕 | Margins of `th:siete` (GHU X, T9). |
| | `SieteMoments` 🆕 | Bridge of the active moments (GHU X, T9, gap H2, moments part). |
| | `SieteScale` 🆕 | Homogeneity of `dataMap` in `f` (GHU X, T9, gap H4(c)). |
| | `SieteSmooth` 🆕 | `dataMap` is smooth (GHU X, T9, gap H4(b)). |
| | `SieteStatement` 🆕 | Statement of `th:siete` (GHU X, T9): seven data for seven parameters. |
| | `SieteTraces` 🆕 | Bridge of the traces (GHU X, T9, gap H2, traces part). |
| | `SingularModel` 🆕 | Singular realization with three local rows. |
| | `Slopes` 🆕 | Local slopes and attainable exponents. |
| | `SmithBinet` 🆕 | Minimal orders of minors and matrix products. |
| | `SmithCompression` 🆕 | Doubling of the Smith exponents by sectorial compression. |
| | `SmithFrame` 🆕 | Analytic frame of a minor of minimal order. |
| | `SmithNetwork` 🆕 | Local orders of the physical response. |
| | `SmithOrder` 🆕 | Real orders of complex germs and matrices. |
| | `SoloElimination` 🆕 | Exclusion of collisions for eight moments. |
| | `SoloOuter` 🆕 | Bound for recovering the insertions from their exterior product. |
| | `Sparse` 🆕 | Laplace expansion for the four sparse minors. |
| | `SpectralBaseline` 🆕 | Conservative spectrum and separation of thirteen eigenvalues. |
| | `SpectralCenter` 🆕 | The fourteen coordinates from the thirteen rows. |
| | `SpectralCoefficients` 🆕 | Physical coefficients and centered coordinates. |
| | `SpectralCore` 🆕 | What the orders nine, ten and eleven distinguish. |
| | `SpectralElimination` 🆕 | Exact elimination of the first five rows. |
| | `SpectralExact` 🆕 | Exact inversion from the ordered masses. |
| | `SpectralFirst` 🆕 | Rational spectral windows. First boundary. |
| | `SpectralFloor` 🆕 | Rational spectral windows. Lower threshold. |
| | `SpectralForm` 🆕 | Homogeneous coordinate in t and polynomial of six roots. |
| | `SpectralHermitian` 🆕 | The Hermitian matrix before and after the insertions. |
| | `SpectralHigh` 🆕 | Rational spectral windows. Regions between levels and upper end. |
| | `SpectralIntervals` 🆕 | Six roots separated by open intervals. |
| | `SpectralLower` 🆕 | Rational spectral windows. First double level. |
| | `SpectralMasses` 🆕 | Interlacing by absolute value. |
| | `SpectralNewton` 🆕 | Newton identities with scale. |
| | `SpectralOptimal` 🆕 | The two thresholds are necessary. |
| | `SpectralOrdered` 🆕 | Interlacing the list of roots with the spectral basis. |
| | `SpectralParameters` 🆕 | Coordinates of the real box and centered polynomial. |
| | `SpectralPolar` 🆕 | Control of signs by rational polarization. |
| | `SpectralPrefix` 🆕 | Prefixes of powers, observables and center. |
| | `SpectralRows` 🆕 | Resolvent and moments on the reduced spectrum. |
| | `SpectralScale` 🆕 | The four initial quotients of the inversion. |
| | `SpectralSingular` 🆕 | The six singular values of D and the uniform separation. |
| | `SpectralSlots` 🆕 | Characteristic polynomial of the thirteen fields. |
| | `SpectralUpper` 🆕 | Rational spectral windows. Second double level. |
| | `SpectralWeyl` 🆕 | Monotonicity by quadratic forms in an ordered basis. |
| | `Support` 🆕 | Vanishing on the support of the matrix integral. |
| | `ThreeBranches` 🆕 | Classification of three families by the local slopes. |
| | `TreeRate` 🆕 | From the mass matrix to the unpolarized integral. |
| | `Triangles` 🆕 | Integral obstruction by orbit of weights and conservation of the chiral index. |
| | `TriangularChart` 🆕 | Regular charts in dimension three. |
| | `UpperBounds` 🆕 | T7. Scalar bounds on the box open by s > 0. |
| | `UpperBox` 🆕 | T7. Boundedness on the box and scale margins. |
| | `UpperCenter` 🆕 | T7. Change of scale and origin up to order eleven. |
| | `UpperDivision` 🆕 | T7. First monic division. |
| | `UpperFinal` 🆕 | T7. Last coordinates and margin of the inverse. |
| | `UpperInsertions` 🆕 | T7. Identification of the two insertions without individual singularity. |
| | `UpperNewton` 🆕 | T7. From the ordered masses to the thirteen coefficients. |
| | `UpperPortal` 🆕 | T7. Recovery of the portal from orders nine to eleven. |
| | `UpperProof` 🆕 | T7. Global bound of the inverse of the ordered masses. |
| | `UpperRate` 🆕 | T7. Arithmetic of the uniform estimates. |
| | `UpperScale` 🆕 | T7. Stable choice of the scale. |
| | `UpperSmall` 🆕 | T7. Increments and losses of powers. |
| | `WindowContinuity` 🆕 | Continuity of the two-window kernel. |
| | `WindowKernel` 🆕 | Strict order of the responses of two windows. |
| | `Windows` 🆕 | Two windows with unknown gain. |
| `Physics.Particles.GaugeHiggsUnification` | `NotchCentreCharge` 🆕 | The bialternant `N = det (yᵢ^{μⱼ})` of `s_λ(1, −1, t, t⁻¹)` over `ℤ[T;T⁻¹]` vanishes iff `Odd b ∧ ((Odd a ∧ Odd c) ∨ a = c)`; `D(−t) = (−1)^{a+2b+3c} D(t)`; degenerate irreps have even centre charge `a + 2b + 3c` |
| | `NotchDecoupling` 🆕 | The leading curvature `𝒟 = π² (∑_{m ≡ 2 (4)} m² δ(m) − ∑_{m ≡ 0 (4)} m² δ(m))` is linear in `δ` and vanishes when `δ = 0` on even levels, so the fermion sector decouples; on `range (2N)` it is `−4π² ∑ (−1)^{m'} m'² δ(2m')` |
| | `BlindCount` 🆕 | The blind set in partition coordinates (two branches) equals `N = 0`; `l₁` is odd on it; the shell `l₁ = 2k+1` has `⌈(k+1)²/2⌉` blind partitions |
| | `CosetCensus` 🆕 | Boundary conditions `[p; q, r; s]` on `S¹/ℤ₂`: the label `(p+q, q+s)` is a complete invariant of the equivalence, `(N+1)²` classes, of which `⌊(N+1)²/2⌋` have a reflection-coset sector |
| | `OddEighths` 🆕 | `SU(7)` moments: `8D ≡ 2A₄ + 3 (mod 6)` and `2W` odd for every bulk content, for both gauge seeds; `8D` odd if the gauge contribution is odd |
| | `R60JointExistence` 🆕 | Farkas certificate: four anomaly-neutral additions realize `±Θ₀₁`, `±Θ₂₃`, so the localized tadpole never obstructs an anomaly-free completion of `(3, 60)` |
| | `R60LocalizedAnomaly` 🆕 | Localized cubic anomalies of the `60` of `SU(4)`: numerators `−6`, `6`; both independent of the Wilson line, the mixed `C² · U(1)` piece not |
| | `ScalarCPSource` 🆕 | `Im (λ (conj v₁ · v₂)²) = 0` for real `λ, v₁, v₂` |
| | `InternalU1MixingNoGo` 🆕 | `Even n₃` and `3 n₃ − 2 n₄ = 1` are incompatible |
| | `SU7WeightChannels` 🆕 | Charge channels of `7`, `28`, `48`, `84` of `SU(7)` from their weights; gauge coefficients of both seeds (shift `Δ(8D) = 9`, `ΔA₄ = 9/2`, `ΔW = 0`); the computed moments `(8D, 2A₄)` of the eight bulk multiplets equal the data of `OddEighths` |
| | `USp4WeightMoments` 🆕 | The `13`-dimensional contents `5 + 4 + 4` and `1 + 1 + 1 + 5 + 5` of `USp(4)` have equal weight moments up to degree `3` and differ by `(0, 0, 24, 0, 0)` in degree `4`; dimension, second and fourth moments determine the multiplicities |
| | `HiddenCentreBasis` 🆕 | In the `(1, 5, 4)` basis, dimension, second moment and central action `a + 5b − 4c` determine the multiplicities; the two candidates have central actions `−3`, `13` |
| | `TorusTwistBasis` 🆕 | `2 · periodic = dim + center` in the `(1, 5, 4)` basis; dimension, second moment and periodic count determine the multiplicities |
| | `ChargeQuantization` 🆕 | `p A + q B + r C` is integral on the cocharacters of `S(U(2) × U(3))` iff `t ∣ p, q, r`; the transfer coefficients `(16 − 3p, −3q, −3r)` never satisfy `x + y + 2z = 0` (residue `1 mod 3`) |
| | `WallDeterminants` 🆕 | Rank-one wall determinant `a b x²`; neutral `3 × 3` Gram determinant `a b x² (k + a(1 − d²))` and its sum-of-squares form; rationalized gap `(r + t − z)(r + t + z) = 4rt(1 − c)` |
| | `AlignmentPolynomials` 🆕 | `9p⁴ + 2p²q² + 9q⁴ = 5(p² + q²)² + 4(p² − q²)²`; descent numerators `4e²(e² − 8)`, `−16e²` |
| | `EffectivePotentialAlgebra` 🆕 | Coefficients of the potential in `h r`; third and fourth logarithmic derivatives `c − 3ab + 2a³`, `d − 4ac − 3b² + 12a²b − 6a⁴`; `2 × 2` covariance pullback and minors |
| | `LinearResponseIdentities` 🆕 | The two-pole linear response is independent of the quartic coupling; `(a + b)(a u² + b v²) − (a u + b v)² = a b (u − v)²` |
| | `SU7ColourParity` 🆕 | `P₆ = diag(+,+,+,−,−,−,−)`: `P₆(i)P₆(j) = −1` iff exactly one index is a colour index; exactly `24` such components |
| | `SU7QPhiSelection` 🆕 | An operator of charge `A ≠ 0` is unprotected by a vev of charge `q > 0` iff `q = \|A\|/n`, `n ≥ 1`; charge `0` is never protected; `q = 3/2` protects iff no `2l_j` is divisible by `3` |
| | `SU7RealPairing` 🆕 | With diagonal `±1` parities, `(i, j̄) ↦ (j, ī)` pairs the surviving components of the adjoint with equal chirality and opposite charges: no chiral state; on the paper's data `18/18` and `24/24` paired, controls `Sym² 7`, `Sym³ 7` leave `10` and `34` unpaired |
| | `TwoThreeIndependence` 🆕 | `2^a 3^b = 1` with integer exponents forces `a = b = 0` (`2`- and `3`-adic valuations) |
| `Physics.Particles.StandardModel.AxionCouplings` | `SpinPeriod` 🆕 | Periods `p a + q b + 2 r c ∈ t ℤ` iff `t ∣ p, q, 2r` (spin) versus `t ∣ p, q, r`; for the `q = 6` row of Choi–Forslund–Lam–Shao the spin condition is `18 K₂ + 24 K₃ + K₁ ≡ 0 (mod 36)` and forces `6 ∣ K₁` |
| `Physics.Particles.StandardModel.SMEFT` | `AllOrdersSelfCouplings` 🆕 | All orders in `α`: `δκ₄ − 6 δκ₃ = α(3α³ + 30α² + 35α − 4)/(3(α+1)²)`, `δκ₅ − 15 δκ₃`, `δκ₆ − 15 δκ₃` in closed form; dimension-8 breaking at first order; catalog `δκ₇ … δκ₁₂` with `δκ₁₁ = δκ₁₂` |
| | `TopEdgeCollapse` 🆕 | At the degree-12 edge the 11- and 12-point contributions coincide; the 12-point one is `246400 α⁴/(1 + α)²` |
| | `HiggsSelfCouplings` 🆕 | Tree-level matching of the Higgs self-couplings: `O_φ = (vh + h²/2)³`; `c_φ` pieces with `δκ₄ = 6 δκ₃`; `δκ₄ − 6 δκ₃ = −(4/3)(v²/Λ²) C_{H,kin}`, so the ratio is `6` iff `C_{H,kin} = 0`; leading order `δκ₅ − 15 δκ₃ = δκ₆ − 15 δκ₃ = −5 (v²/Λ²) C_{H,kin}` |
| `Physics.QuantumMechanics.KerrOscillator` | `NoFloorSteps` 🆕 | Displaced polynomial generators of degree `k`, averaged over `±R`, minus their scalar part and divided by `R^(2(k−1))`, converge on each vector of a common invariant domain to `cₖ(k²AB + k(k−1)/2 (A² + B²))`; gates approximated in arbitrarily short time are closed under products (if evolutions can be concatenated) and strong limits. Two ingredients of a proof; the passage to evolutions and the theorem without a floor are **not** formalized |
| `Physics.QuantumMechanics.SpeedLimit` | `MargolusLevitin` 🆕 | `1 − (2/π)(x + sin x) ≤ cos x`; Margolus–Levitin: orthogonality at time `τ` forces `π ≤ 2⟨E⟩τ` (`ℏ = 1`) |
| | `MandelstamTamm` 🆕 | `L¹` Mandelstam–Tamm bound `1 ≤ D₁ τ` with `D₁` the mean absolute energy deviation; textbook form `1 ≤ ΔE · τ` via `D₁ ≤ ΔE` |
| | `FixedAxisSaturation` 🆕 | The Mandelstam–Tamm integral bound `arccos ‖⟨ψ₀, ψ_T⟩‖ ≤ ∫₀ᵀ ΔE` is an EQUALITY for every fixed-axis two-level pulse `H = f σₓ/2`, `f ≥ 0`, `∫f ≤ π`; a π pulse reaches an orthogonal state with `∫ΔE = π/2` whatever the shape `f`; strict for `π < ∫f < 3π`; for continuous `f` the trajectory solves `ψ′ = −iHψ` |
| | `AntipodeFloor` 🆕 | `‖∑ wⱼxⱼ/(1 − xⱼz)‖ ≥ ∑ wⱼxⱼ/(1 + xⱼ)` on the unit circle for `wⱼ ≥ 0`, `xⱼ ∈ [0, 1)` |
| | `DominantPopulation` 🆕 | A population larger than 1/2 forbids orthogonality: 2 p j − 1 ≤ \|∑ p k e^{−i E_k t}\|; 🦉 also in Isabelle (`Isabelle/AFP/Polylog_Antipodal_Floor`, submitted to the AFP) |
| | `ZielinskiZych` 🆕 | Zieliński–Zych fractional-moment speed limits for every α > 0 (the inequality they state without proof, proved here for all α; α ≥ 1 added 27-oct-2026) and their limit α → 0: the dominant-population criterion; 🦉 also in Isabelle (`Isabelle/AFP/Quantum_Speed_Limits`, submitted to the AFP), for 0 < α ≤ 1, with the qubit–bus–qubit relay: minimal time π/√2 ≤ G·T, dephasing excess, the time–occupation frontier, and with a lossy bus the exact error floor and the frontier for partial transfer; the end qubits must be occupied (`Relay_Endpoints`, every measurable bounded control) and the windows with a rate per element (`Relay_Windows`), used by «Quantum state transfer through a lossy bus» |
| | `TwoQubitEntangling` 🆕 | Certified speed limit for entangling two qubits with arbitrary local control: if piecewise evolutions `exp(−iτ(A⊗1 + 1⊗B + H))` with `‖H‖ ≤ J` take a product state to a Bell state, then `J Σ τ ≥ √(2 − √2)` (2.6 % below the optimum `π/4` for an exchange coupling); a Bell state is at distance `≥ √(2 − √2)` from every product state; Duhamel `‖e^(X+Y) − e^X‖ ≤ ‖Y‖` for skew-Hermitian matrices. |
| | `QuditEntangling` 🆕 | Exact entangling speed limit in ANY local dimension (qudits, ancillas): with interaction `‖H‖ ≤ J` and arbitrary local control, reaching a state whose overlap with every product state is `≤ λ` takes `J T ≥ arccos λ`; a Bell pair needs `J T ≥ π/4`, attained by `J·Z⊗X` (`entangling_time_tight`); Fubini–Study angle triangle inequality and the step bound `∠(e^(X+Y)ψ, e^Xψ) ≤ ‖Y‖`. Known for two qubits (Dür et al. 2001; Vidal–Hammerer–Cirac 2002). |
| | `QuditEntanglingShift` 🆕 | The entangling bound with the shifted norm: `arccos λ ≤ J · ∑ τₖ` whenever `‖H − c·1‖ ≤ J` for some real `c` (the identity part is a local term absorbed into the control); with the spectral half-width `(M−m)/2` as hypothesis. Two-qubit Heisenberg `XX+YY+ZZ = 2·SWAP − 1`: shifted norm 2 instead of 3, so a Bell pair needs `T ≥ π/8` (Dür–Vidal–Cirac–Linden–Popescu 2001 show `π/8` is achievable; only the lower bound is proved here). Also the same `π/4` bound when the target is `(P ⊗ Q)·Bell` with `P, Q` unitary (plain and shifted), hence for every gate locally equivalent to CNOT on the qubit subspace (e.g. IBM's echoed cross-resonance gate); the ECR matrix itself is not formalized |
| | `GateEigenphases` 🆕 | Gate-time lower bound from the eigenphase gap: an ordered product of `exp(−iτₖHₖ)` with spectral half-width `‖Hₖ − cₖ·1‖ ≤ Ω/2`, equal to a gate `G` up to a global phase, takes `Ω·∑τₖ ≥ |φⱼ − φₖ|` for eigenphases of `G` on orthogonal eigenvectors with gap `≤ π` (elementary proof via the shifted Mandelstam–Tamm bound; gaps `> π` are not claimed). Corollary: CZ needs `Ω·∑τₖ ≥ π`, matching `T⋆(CZ) = π/Ω`. General bound `T ≥ Δφ⋆/Ω` is eq. (3) of Nelson–Barnes, arXiv:2604.23031 (2026) |
| | `ApproxSpeedLimits` 🆕 | Robust versions of the exact speed limits, with a state infidelity `ε` (of one input/output pair, not an average gate infidelity) and the triangle inequality of the Fubini–Study angle: if the evolution maps a unit product vector to a unit `Φ` with `‖⟪Bell, Φ⟫‖² ≥ 1 − ε`, then `J·∑τₖ ≥ π/4 − arcsin √ε` (plain and shifted coupling; exact case `ε = 0`: Dür et al. 2001); a state transfer `ψ₀ → ψ` with fidelity `≥ 1 − ε` to an orthogonal `ψ₁` needs `Ω·∑τₖ ≥ 2·arccos √ε` (tight for `H = (Ω/2)σₓ`, remark only). Statements suggested by an external review |
| | `SpectralArc` 🆕 | Spectral-arc bound with no restriction on the gap: with the sphere angle `arccos Re⟪u,v⟫` (triangle inequality from Mathlib, unitary invariance, Duhamel step `∠(e^Y ψ, ψ) ≤ ‖Y‖`), the centred product `∏ exp(−iτₖ(Hₖ−cₖ))` moves every unit vector by at most `(Ω/2)∑τₖ`; hence all eigenphases of a gate `G = U/ω` fit in an arc of length `Ω∑τₖ` modulo `2π` (`spectral_arc_le_time`; Nudel'man–Švarcman 1958, Thompson 1986, Miglioli arXiv:2310.06331 Thm 4.4/Cor 4.5). Corollary: `diag(e^{3iπ/4}, e^{iπ/4}, e^{−iπ/4}, e^{−3iπ/4})` (Nelson–Barnes, arXiv:2604.23031, Table I) needs `Ω∑τₖ ≥ 3π/2` (`u4d_time_ge`) |
| | `ZetaStateFloor` 🆕 | The zeta states p n ∝ (n+1)^{−s} never get closer to orthogonality than 1 − 2^{1−s}; η(s) = (1 − 2^{1−s}) ζ(s); 🦉 also in Isabelle (`Isabelle/AFP/Polylog_Antipodal_Floor`, submitted to the AFP) |
| | `ExchangeQuadrature` 🆕 | Exchange operator `E = a†⊗a + a⊗a†` of two truncated `d`-level oscillators: if `x` is a real unit eigenvector of `Q = a + a†` with eigenvalue `λ` then `λ²/2 ≤ ‖E‖`; `‖E‖ ≤ 2(d−1)` (via `‖a‖ ≤ √(d−1)` and `‖A⊗B‖ ≤ ‖A‖‖B‖`); so `1 ≤ 2‖E‖/λ² ≤ 4(d−1)/λ²`. With `λ_d` the largest eigenvalue of `Q` (Rayleigh supremum, with a unit eigenvector and `⟪v,Qv⟫ ≤ λ_d‖v‖²`), the uniform test vector on the last `m` levels gives `λ_d ≥ 2(1−1/m)√(d−m)`, hence `2‖E_d‖/λ_d² ≤ (d−1)/((d−m)(1−1/m)²)` and `2‖E_d‖/λ_d² → 1` (`ratio_tendsto_one`, `m = ⌊√d⌋`; elementary rate, weaker than DLMF 18.16.17). Matrix-analytic part only: the CZ-time sandwich `π/(4gκ_d) ≤ T ≤ π/(2gλ_d²)` (Wocjan–Rötteler–Janzing–Beth) is not formalized |
| | `RefinedCZBound` 🆕 | Refined CZ bound for exchange-coupled qutrits (trace lemma; argument suggested by an AI reviewer, ChatGPT/OpenAI, checked numerically and formalized here): for unit `v, w ∈ ℂ³` and rank-two projectors `P = 1 − |v⟩⟨v|`, `(1/4) Re Tr[(P_v ⊗ P_w) H_c²] ≤ 97/32` with `H_c = a†⊗a + a⊗a†` (`refined_cz_lemma`; closed-form `trace_expand` from the explicit `9×9` matrix `H_c²`, AM–GM on the cross term, completing the square), equality at `v = w = √(7/8)|0⟩ + √(1/8)|2⟩` (`refined_cz_equality`). The time bound `T √(97/32) ≥ π/4 − arccos(1 − e)` (Duhamel comparison with the local trajectory) is not formalized |
| | `FreeOrbitFloor` 🆕 | A free set `F` of states and a self-adjoint involution nonnegative on `F`: going from `F` to overlap at least `1 − e` with an odd target takes `J ∑ τ ≥ π/4 − arccos(1 − e)`; the closeness of each step to the free one is a hypothesis |
| | `FiniteParity` 🆕 | On a finite commutative ring, `⟨f, Pf⟩` is `0` or `\|R\|` for a quadratic phase and `0` or `1` for a point mass (`P` the parity) |
| | `GaussianFloor` 🆕 | Leaving the Gaussian states of `L²(ℝ)`: with an interaction of norm at most `J`, an odd target, reached with overlap at least `1 − e`, takes `J T ≥ π/4 − arccos(1 − e)`; the interaction picture and the invariance of Gaussian states under the free propagator are hypotheses |
| | `StabilizerFloor` 🆕 | Finite commutative ring, instantaneous free gates and Hermitian steps with `‖H‖ ≤ J`: going from a free state to overlap at least `1 − e` with an odd target takes `J ∑ τ ≥ π/4 − arccos(1 − e)` |
| | `ChargeFloor` 🆕 | Transmon driven through its charge: from `ψ`, reaching `t` with overlap at least `1 − e` takes `E_J T ≥ arccos(∑ \|tₙ\|\|ψₙ\|) − arccos(1 − e)`, whatever the voltage (the interaction picture and the bound `E_J` are hypotheses here; `JosephsonFloor` proves the bound) |
| | `LabFrame` 🆕 | Schrödinger equation with an unbounded symmetric `H₀(t)` and a bounded `B(t)` within `D` of a scalar: the free and the full solution from the same unit vector separate by an angle at most `D T` |
| | `JosephsonFloor` 🆕 | Builds `E_J cos φ` and the free phases on `ℓ²(ℤ)`, proves the bound `E_J`, and gives the time floor of a transmon driven through its charge (equation taken in the interaction picture) |
| | `LadderFloor` 🆕 | Energies `ωn + g(n)` with `g` bounded and a linear drive of any amplitude: reaching the first level from a coherent state, with overlap at least `1 − e`, takes `(osc g / 2) T ≥ arccos(e^(−1/2)) − arccos(1 − e)` (the interaction picture and the invariance of coherent states under the free part are hypotheses; does not apply to a Kerr term) |
| | `CliffordGates` 🆕 | Finite field of odd characteristic: quadratic phases, invertible affine maps and the Fourier transform preserve the finite Gaussian states, so the floor `J ∑ τ ≥ π/4 − arccos(1 − e)` for going from a free state to overlap at least `1 − e` with an odd target holds with the group they generate as free gates |
| | `Attained` 🆕 | If `⟪g, Sg⟫ = 0` for a free state `g` and a self-adjoint linear involution `S`, the floor `π/4` is attained: a constant generator of norm at most `J` prepares the odd state `(g − Sg)/√2` in time `π/(4J)` |
| | `CoherentFloor` 🆕 | Schrödinger equation on `ℓ²(ℕ)` with `H = ωn + u(t)(a + a†) + B(t)`, `u` continuous, `B` symmetric and bounded, coherent start: a floor for odd targets, and one for the first level when `B = g(n)` is diagonal and constant in time; the driven oscillator and its coherent solution are built, the solution of the full equation is assumed (does not apply to a Kerr term) |
| `Physics.Supergravity.AnomalyQuantization` | `U2Example` 🆕 | The `U(2)` form `(2 b₀ (m − n)² + b₁ (m + n)²)/8` of Monnier–Moore–Park is integer-valued iff `2 b₀ + b₁ ≡ 0 (mod 8)`; `4 ∣ b₀ ∧ 8 ∣ b₁` is sufficient, not necessary (`(1, 6)`); two samples decide integrality with rational coefficients |
| `Probability` | `Kemeny` 🆕 | Kemeny's constant: for a finite Markov chain with stationary `π` and finite hitting times, `Σ_t π_t m_st` does not depend on the start `s`. |
| `Probability.Distributions.Superstatistics` | `LaplaceMixture` 🆕 | A centered Gaussian with exponentially distributed variance (rate `λ`) has a Laplace marginal with rate `√(2λ)`; the Glasser integral `∫ v^{−1/2} e^{−a/v − bv} dv = √(π/b) e^{−2√(ab)}` |
| | `StudentMixture` 🆕 | The Gaussian–Gamma precision mixture is the Student-t density (with the `b^a` normalization); `E[Z²] = 1`, `E[Z⁴] = 3`; variance mixtures `√V · Z` have excess kurtosis `3 Var(V)/E[V]² ≥ 0` |
| `Reusable` | `Geometry`, `MeasureTheory`, `Analysis`, `Polynomial`, `Combinatorics`, `LinearAlgebra`, `AlgebraicGeometry`, `NumberTheory`, `GroupTheory`, `Logic` 🆕 | The reusable layer: one hundred and twenty general results of the archive under stable names `Formalizations.Reusable.*` (see [Reusable layer](#-reusable-layer) and `Reusable/manifest.toml`) |
| `RepresentationTheory` | `G2Counts` 🆕 | Divisibility counts of the six G2 positive-root values at q = 2, 3 (the arithmetic half of a character-vanishing corollary). |
| `RepresentationTheory` | `SpinRhoLine` 🆕 | Product of sines `∏_{k=1}^{n-1} 2 sin(kπ/n) = n`; the spin values on the ρ-line, `∏_{j=1}^{m} 2 sin(jπ/(2m+1)) = √(2m+1)` (type B, also in cosine form) and `∏_{j=1}^{m-1} 2 sin(jπ/2m) = √m` (type D), each an integer iff `2m+1` (resp. `m`) is a square; the Dirichlet kernel and the index shift `sin((hq+r)π/q) = (−1)^h sin(rπ/q)`. The identification with the spin characters is not formalized. |
| `RepresentationTheory.Symplectic` | `ResidueCapacity` 🆕 | The type-C residue identity `2R + 2m = P(x)² + P(2x)` in `ℤ[G]`; `N_q(x) ≥ N_q(ρ)` with equality iff the capacities hold, and then `R x = R ρ` |
| | `ResidualHistogram` 🆕 | In `ℤ[ZMod q]`, for `N_q(ℓ) = N_q(ρ)` and `m = uq + v`: `P_ℓ = 2u·T_q + C_S` (`v ≤ a`) or `2(u+1)·T_q − C_S` (`v > a`), and the difference `R_ℓ − R_ρ` of the residue histograms is the histogram difference of `C_r` or `D_r` at `S` and at `ρ_H` (Proposition 9.2 of the ρ-line note); also the residue identity of type `D` |
| | `DimsFactorisation` 🆕 | Theorem 8.1 of the ρ-line note (k = 2: `‖Q(ζ)‖ = ∏_{q∣(ℓ,α)} (ℓ,α)/q`) and Theorem 10.1 for odd `d`: the ratio `∏_{q∣(ℓ,α)}(ℓ,α)/∏_{q∣(ρ,α)}(ρ,α)` factors as `\|dim Sp_{2s}(ν⁰)\|·\|dim SO_{2s+1}(ν^{q/2})\|·∏_c \|dim GL_{2s+1}(ν^c)\|`, one Weyl-dimension product per folded class (the occupancies of the classes taken as hypotheses) |
| | `RhoLineSign` 🆕 | Theorem 7.1 of the ρ-line note: at `ζ = e^{2πi p/q}` with `dq = 2m + 2` and `p` coprime to `q`, `ζ^{−(λ,ρ)}·Q(ζ) = (−1)^{E_{p,q}} · ∏_{q∣(ℓ,α)}(ℓ,α) / ∏_{q∣(ρ,α)}(ρ,α)` with `E_{p,q} = Σ_α ⌊p(ℓ,α)/q⌋ − ⌊p(ρ,α)/q⌋` — the exact value with its sign (that `ζ^{−(λ,ρ)}Q(ζ)` is the character is formula (2), not formalized) |
| | `RhoLineDvd` 🆕 | `F_ρ ∣ F_ℓ` for every `ℓ` of length `m` with positive pairings, over any commutative ring (cofactor `± ∏_d Φ_d^{N_d(ℓ) − N_d(ρ)}`, since `ρ` minimizes `N_d` for every `d`); hence Theorems 3.1, 7.1 and 8.3 of the ρ-line note without the quotient hypothesis (formula (2), the identification with the character, remains outside Lean) |
| | `DimsFactorisationEven` 🆕 | Theorem 10.1 of the ρ-line note in both parities: for odd `d` the occupancies of the folded classes follow from `N_q(ℓ) = N_q(ρ)` (`dims_odd_occ`), and for even `d` exactly one class has a free place and `\|∏_{q∣(ℓ,α)}(ℓ,α)/∏_{q∣(ρ,α)}(ρ,α)\| = κ·\|dim Sp\|·\|dim SO\|·∏\|dim GL\|` with `κ = 1` if the free place is in the class 0 and `κ = 2` otherwise (`dims_even_occ`) |
| `RepresentationTheory.Symplectic` | `RhoLine` 🆕 | The ρ-line of `Sp(2m)` from the product `F_x = ∏_{α>0}(1 − X^{(x,α)})`: if `F_y · Q = F_x`, then at a primitive `q`-th root `ζ` the value `Q(ζ)` is nonzero iff `N_q(x) = N_q(y)` (Theorem 3.1 of the note), its exact value when the counts agree (`eval_quot`), and at the powers of `a_P` (`dq = 2m + 2`) the non-vanishing factors cancel in modulus (Lemma 8.4) and `‖Q(ζ)‖ = ∏_{q∣a} a / ∏_{q∣b} b` (Theorem 8.3). That `ζ^{−(λ,ρ)} Q(ζ)` is the character (Weyl's formula on the ρ-line) is not formalized. |
| `RepresentationTheory.Symplectic` | `DimsFactorisation` 🆕 | At `k = 2` (`q = m + 1`) every divisible pairing of `ρ` equals `q`, so `‖Q(ζ)‖ = ∏_{q∣(ℓ,α)} (ℓ,α)/q` (Theorem 8.1 of the ρ-line note, from `RhoLine.thm_valgen`); and Theorem 10.1 for odd `d` (`dims_odd`): the ratio of the divisible pairings factors as `|dim Sp_{2s}(ν⁰)|·|dim SO_{2s+1}(ν^{q/2})|·∏_c |dim GL_{2s+1}(ν^c)|`, one Weyl-dimension product per folded class (the occupancies of the classes taken as hypotheses; even `d`, with `κ`, is not formalized). |
| `RepresentationTheory.Symplectic` | `SurvivorCount` 🆕 | Survivors of type `C_m` modulo `q`, for every `q`: `N_q(x)` as a convex cost of the occupancies of the folded classes `{c, −c}` (`n²` on a fixed class, `n(n−1)/2` on the others); the minimal profiles (`N_q(x) = N_q(ρ)` iff each class holds its prescribed number of rows, in the two regimes `v ≤ a`, `v > a` with `m = uq + v`); and the closed count of Theorem 11.1 of the ρ-line note, `#{x ∈ (ℤ/q)^m : N_q(x) = N_q(ρ)}`, with the denominators cleared. Also `fibre_count`: the number of maps with prescribed fibre sizes over a partition (a multinomial with weights) |
| `RepresentationTheory.Symplectic` | `WeylProductMs` 🆕 | `μ_q` with one point `a` removed: the ordered Vandermonde `∏_{x≠y}‖x − y‖ = q^{q−2}`, and `∏_{xy≠1}‖1 − xy‖ · ∏_{x²≠1}‖1 − x²‖ = q^{q−2} · ∏_{x∈μ_q, x²≠1}‖1 − x²‖`; hence the moduli of the non-vanishing factors of the `C_{q−1}` Weyl product do not depend on the removed point (Proposition 8.2 of the ρ-line note) |
| `RepresentationTheory.OrbifoldAlphabet` | `SymplecticBuild` 🆕 | Proposition 2 of the orbifold alphabet: `ρ ⊗ I₂` preserves `B ⊗ ε` when `ρᵀBρ = B`; `B ⊗ ε` is antisymmetric for `B` symmetric and `ε` antisymmetric; a unitary `ρ ⊕ ρ̄` preserves `J = [[0, I], [−I, 0]]` |
| `RingTheory` | `KostantAlphabet` 🆕 | Alphabet of the k-th power of the Kostant element: multiset identity A = d.mu_q minus two points, by parity of gcd(k, 2m+2). |
| `RingTheory.AffineSemigroup` | `OrbifoldProduct` 🆕 | `(S¹/ℤ₂)^k`: `4^k` distinct generators spanning a space of dimension `3^k` (the generator matrix is the `k`-th Kronecker power of a rank-3 `4 × 4` matrix), `∑ C(k,j)2^j = 3^k`; `4^k > 2·3^k − 2` for `k ≥ 3`, so (with Fischer–Morris–Shapiro's Cor. 3.4 as hypothesis) not a complete intersection; every generator spans an extreme ray (one-hot block vectors of distinct choices); and too many edges to be a cut ideal |
| `RingTheory.DGH` | `Basic` | The Dubrovin–Gräter–Hanke stratification `D : Ordinal → Set R` |
| | `JakobsOrder` | Jakobs' order = Dershowitz–Manna order |
| | `Hessenberg` | Jakobs' order through the Hessenberg natural sum |
| | `Absorb` | Absorption of a layer of inverses; `(a⁻¹ + b⁻¹)⁻¹ = b (a + b)⁻¹ a`; Hua's identity `a − (a⁻¹ + (b⁻¹ − a)⁻¹)⁻¹ = a b a` |
| | `Finite` | Finite strata; `D M ω` as a subring |
| | `Epsilon0` | The stratification closes at `ε₀` (`kappa_le_epsilon0`) |
| | `FqLower` | Combinatorial core of `κ(F_q(x)) = ω²` |
| `RingTheory.FreeField.ThreeAxes` | `Basic` | Shared definitions: the block matrix `[[A+B, A],[A, A+C]]`, an explicit `4×4` determinant, square-zero `2×2` matrices, witness matrices |
| | `ExactArc` | Traceless `2×2` squares are scalar; scalar evaluation; characteristic `p` |
| | `Extractors` | Trace and determinant extractors; Fox decomposition of a commutator |
| | `TraceResidue` | Residues along square-zero directions |
| | `DegenerateResidue` | Degenerate-residue identities; explicit witnesses |
| | `WeightedTrinomials` | Hidden commutator in `GL₂`; weighted trinomial curve with `Nᵢ² = 0`; `2×2` Schur inverse over any ring |
| | `AtomCertificate` 🆕 | Integer certificate of a `9×9` atom: `Q·Kᵢ = 16·Qᵢ`, `det Q = 256`, a rank-one identity, and two `9×9` determinants (`5·2⁵⁶`, `2⁴⁹`) via a triangular factorization certificate |
| | `QuaternionResidues` 🆕 | Integral quaternions mod `5`: six rank-one residues, products vanish exactly on inverse pairs, nonzero along reduced words |
| | `InverseIdentities` 🆕 | Inverse identities over any division ring: `(p⁻¹+q⁻¹+r)⁻¹ = q(prq+p+q)⁻¹p`, Woodbury corners of the harmonic matrix, block Schur compression, explicit inverses of chain and cycle matrices |
| | `SizeChainPencil` 🆕 | A diagonal matrix with distinct eigenvalues and the cyclic permutation matrix generate `M_d(K)`; `diag(3,…,d+2) − 1 − C_d²` is invertible (Gershgorin); the `F^{(λ)}` case: invertibility iff `λ ∉ {−1,0,1,2}` |
| | `Criterion` 🆕 | Monotone invariants and stable association; the non-membership criterion with the localization lemma as a named hypothesis; the corank at a representation is a monotone invariant |
| | `ChainPencilConditions` 🆕 | The eight rank conditions (EPIC both sides, `𝒦ᵢᴿ = 𝒦ᵢᴸ = 0`) for the chain pencils `Q₃`, `Q₄`, by `decide` certificates |
| | `ParabolicFamily` 🆕 | The exact arc is the conjugate `Kⁱ U₀ K⁻ⁱ` of an antidiagonal matrix; conjugates of a central square stay central; the parabolic family `N_j = Kʲ N K⁻ʲ = t c_j r_j` with `N_j² = 0` and the cyclic trace law `tr(N_{j₁}⋯N_{j_q}) = t^{2q} ∏ (j_{l+1} − j_l)`; `det (1 + J) = n + 1` |
| | `ArrowMatrix` 🆕 | Explicit two-sided inverse of the arrow matrix `[[diag d, ω], [α, 0]]` over a division ring; its border corner is `−(Σ α d⁻¹ ω)⁻¹` |
| | `ArrowInstances` 🆕 | The witnesses `s⁻¹`, `f_k⁻¹`, `e_d = q_d⁻¹`, `φ_r⁻¹` of the three-axes paper as minus the border corner of the inverse of an arrow matrix |
| | `PhiCompression` 🆕 | Compression of `φ = Σ α d⁻¹ ω + w d₂⁻¹` over a division ring: explicit two-sided inverse of `[[diag d, −ω d₂], [α, w]]` with `φ⁻¹ = d₂ (M⁻¹)_{∞∞}`; scalar Woodbury `φ⁻¹ = c − c (α T ω) c` from a right inverse `T` of `diag d + ω c α`; two-sided block Schur inverse with upper-left pivot over any ring |
| | `BinomialSizeFamily` 🆕 | Explicit two-sided inverse of `diag Δ + u J` over a division ring with `q = u⁻¹ + Σ Δᵢ⁻¹`, derived from Mathlib's Woodbury identity; `q⁻¹ = u − u (Σ_{i,j} H⁻¹ᵢⱼ) u`; `(yⁱ u y⁻ⁱ + u) yⁱ = yⁱ u + u yⁱ`; `det (diag(0, 1, …, 1) + J) = 1`; at the idempotent point (`U = 1 − E₀₀`, `W = 1`, `Y` the cyclic shift) the `d × d` block matrix `U Yʲ + δᵢⱼ (i = 0 ? W : Yⁱ U)` is invertible for every `d ≥ 1` |
| | `QuaternionCurve` 🆕 | `t i`, `t j`, `t k` in `ℍ[R]` square to `−t²` and anticommute pairwise |
| | `QuaternionTheta` 🆕 | The `2 × 2` representation `Θ`: `𝐢 = diag(ι, −ι)`, `𝐣`, `𝐤 = 𝐢𝐣` with `ι² = −1`; `(tq)² = −t² I`, `c ↦ 0`, `det(I + tq) = 1 + t²`, `(I + tq)(I − tq) = (1 + t²) I` |
| `RingTheory.HopfAlgebra.ConnesKreimer` | `Coproduct` 🆕 | Planar rooted trees and the admissible-cut coproduct through the `B₊` cocycle; coassociativity up to `List.Perm` (`coprod_coassoc`) |
| | `Basic` 🆕 | The Connes–Kreimer–Foissy algebra `H k = MonoidAlgebra k (FreeMonoid RTree)` is a Mathlib `HopfAlgebra` (`instCKHopf`); both antipode axioms |
| | `Adams` 🆕 | Adams operators `Ψₙ = id^{⋆n}`, `Ψ₋₁ = S`; local nilpotency of `J = id − u∘ε`; the first Eulerian idempotent `e⁽¹⁾ = log_⋆ id` fixes primitives |
| | `Abelianization` 🆕 | The commutative quotient `H k / ⟨ab − ba⟩` (`RingQuot`) is a `HopfAlgebra` (`instHabHopf`) |
| | `Eulerian` 🆕 | On the commutative quotient: `Ψⁿ` are algebra maps, `Ψᵖ ∘ Ψ^q = Ψ^{pq}`, `Ψⁱ ∘ e⁽¹⁾ = i e⁽¹⁾`, and `e⁽¹⁾ ∘ e⁽¹⁾ = e⁽¹⁾` (`eulerian1_idem_ab`) |
| `RingTheory.Polynomial` | `CyclotomicMultiset` 🆕 | `∏ (X^{dᵢ} − 1) = ∏ (X^{eᵢ} − 1)` over multisets of positive integers forces `{dᵢ} = {eᵢ}` (count the primitive `m`-th roots of unity, then recover the multiset from the divisibility counts) |
| | `GaussianBinomial` 🆕 | `e_k(1, z, …, z^{n−1}) = z^{k(k−1)/2} [n k]_z`, the Gaussian binomial by the `q`-Pascal rule |
| `RingTheory.Polynomial.Chebyshev` | `Docagne` 🆕 | d'Ocagne's identity `S p S (q − 1) − S q S (p − 1) = −S (p − q − 1)` for Mathlib's `Chebyshev.S` |
| `RingTheory.Polynomial.CoefficientRing` | `Division` 🆕 | For monic `F`, `G` with `F G ∈ ℤ[X]`, the subrings generated by the coefficients agree, `A F = A G` |
| | `Operations` 🆕 | Segment polynomials at a primitive `2q`-th root of unity: `A_SU(2m+1) = A_Sp(2m)`, `A_SU(n) = A_SU(q−n)`, `A_SU(n+q) = A_SU(n)` |
| | `Quadratic` 🆕 | `A_SU(n) = A_Sp(q−n−1)` for `q` odd, `n < q` even; for `B = R ⊕ θR`, `θ² = c`: `Algebra.trace` is `2 re + b im`, the trace dual is `(2θ)⁻¹B`, `Ω_{B/R} ≃ B ⧸ (2θ)` |
| | `StableFamilies` 🆕 | If `r` divides `n − 1`, `n` or `n + 1`, the exponents of the `SU(n)` segment modulo `q'` are a multiset invariant under all units (three cases, from one periodicity statement) |
| | `StableIntervals` 🆕 | An affine bijection of `ZMod n` fixing a block of `k` consecutive residues, `2 ≤ k ≤ n − 2`, has `u = ±1`; two Laurent identities for `a1`, `a2` of the spectrum `t^(L−1−2j)` |
| | `Recentering` 🆕 | With `ι μ = μ⁻¹`, a unit `μ^k a ∈ B` (`ι a = a`, `gcd(2k, n) = 1`) puts `μ` in `B`, and `(R[μ])^ι = R` |
| | `Residues` 🆕 | The two top coefficients of `(X − 1)(X^r − 1)^N` and `(X^r − 1)^N /ₘ (X − 1)`; `τ₊, τ₋ ∈ A` from units of `A` |
| `RingTheory.Polynomial.Cyclotomic` | `Migotti` 🆕 | Migotti's theorem: the coefficients of `Φ_{pq}` lie in `{-1, 0, 1}` for distinct primes `p, q` (Lam–Leung decomposition). |
| `RingTheory.PowerSeries` | `LogMul` 🆕 | `logOf (f g) = logOf f + logOf g` and `logOf (fⁿ) = n • logOf f` for constant coefficient `1`, by uniqueness of antiderivatives; coefficient form for `(1 + X)ᵖ` |
| `SetTheory.Ordinal.Gentzen` | `Acc` 🆕 | Well-foundedness below `ε₀` without choice: a syntactic order `slt` (by `ONote.cmp`) and normal form `SNF` on `ONote`; `acc_slt`, `wf_slt`, `ti_syntactic` depend on `propext` only; bridge `slt_iff_lt`, `SNF_iff_NF` to Mathlib's `<` and `NF` |
| | `TwoPow` 🆕 | `2^α` (`twoPow' (ω·γ + m) = ω^γ · 2^m`) and the cut-elimination inequalities L1–L5 of Gentzen's consistency proof, with their counterexamples at `α = 0, 1`, all on `propext` only; bridge: `twoPow'` denotes `2^α` and equals Mathlib's `ONote.opow` |
| | `Ordinals` 🆕 | The same `2^α` and L1–L5 on Mathlib's `NONote` through `repr` (uses choice); transfinite induction from `NONote.lt_wf` |

`FormalizationsTest/Axioms.lean` prints the axioms of every main result.

## 🔗 Relation to Mathlib and other libraries

Where a statement here is a direct consequence of a Mathlib lemma (kept because a paper cites it
by name), the file says so and proves it in one line from that lemma.

- 🧱 **Block inverses and Schur complements.** Mathlib's block inverse
  (`Matrix.fromBlocks₂₂Invertible`, `Matrix.invOf_fromBlocks₂₂_eq`) is stated over a `CommRing`.
  `InverseIdentities.fromBlocks_mul_schur`, `schur_two` and `WeightedTrinomials.schur_r2` are the
  noncommutative versions over any ring, with one-sided inverses.
- ↗️ **Arrow matrices.** Over a commutative ring the inverse of `[[diag d, ω], [α, 0]]` is a case
  of Mathlib's `Matrix.invOf_fromBlocks₁₁_eq`. `ArrowMatrix` gives it over a division ring, with
  the inverse written out and both products checked.
- 🔄 **Conjugates and rank-one determinants.** `ParabolicFamily.units_conj_mul_conj_eq` is
  Mathlib's `Units.conj_pow` with `n = 2` plus centrality; `det_one_add_allOnes` is
  `Matrix.det_one_add_replicateCol_mul_replicateRow` for the all-ones matrix.
- 🔁 **Woodbury.** Mathlib has the matrix identity over a `Ring` (`Matrix.invOf_add_mul_mul`).
  `woodbury_corner` and `woodbury_sum` read one entry of it for the harmonic matrix
  `diag(b, c) + a 𝟙𝟙ᵀ` over a division ring. `BinomialSizeFamily.rankOne_mul_inv` and
  `rankOneInv_mul` are `Matrix.add_mul_mul_invOf_mul_eq_one` and its primed form for
  `diag Δ + u 𝟙𝟙ᵀ`, with the inverse written out entrywise.
- ➗ **Sums of inverses.** `a⁻¹ + b⁻¹ = a⁻¹ (a + b) b⁻¹` is Mathlib's `inv_add_inv'` /
  `invOf_add_invOf`. `three_term_inv` adds a middle term:
  `(p⁻¹ + q⁻¹ + r)⁻¹ = q (p r q + p + q)⁻¹ p`.
- 🔲 **`2 × 2` matrices.** `FinTwo` gives coordinate-free forms of Mathlib's `charpoly_fin_two`,
  `adjugate_fin_two` and `discr_fin_two`, such as `adjugate A = trace A • 1 − A` and the polarized
  Cayley–Hamilton identity.
- 🧮 **Adjugate.** Mathlib's `Matrix.adjugate_fin_succ_eq_det_submatrix` is stated for `Fin n.succ`.
  `Adjugate` gives the diagonal entries for an arbitrary index type.
- 📏 **Rank.** Mathlib has `LinearMap.rank_add_le`, but no `Matrix.rank_add_le` and no rank bounds
  for block triangular matrices. The same two statements over a field also appear, independently,
  in [complexitylib](https://github.com/SamuelSchlesinger/complexitylib).
  `Criterion.corankInvariant` uses Mathlib's `Matrix.rank_mul_le_left`, `rank_mul_le_right` and
  `rank_mul_eq_{left,right}_of_isUnit_det` for monotonicity and invariance; only the padding step
  (`rank (A ⊕ 1) = rank A + card`) uses the block bounds of `Rank`.
- 🎯 **Diagonal dominance.** `SizeChainPencil.det_matE_real_ne_zero` is an application of Mathlib's
  Gershgorin theorem (`det_ne_zero_of_sum_row_lt_diag`), not a new proof of it. That a diagonal
  matrix with distinct eigenvalues and the cyclic permutation matrix generate the full matrix
  algebra is classical; we did not find it in Mathlib, so `adjoin_cyc_diagonal_eq_top` proves it.
- 🧷 **Stable association.** Mathlib has no stable association of matrices or theory of firs.
  `Criterion` defines stable association and takes the localization lemma, the complete
  factorization and Cohn's Cor. 0.5.5 as a named hypothesis; `ChainPencilConditions` does not
  formalize Cohn's Theorem 5.8.8 (conditions ⇒ atom).
- 🔢 **Ordinals.** Mathlib's natural (Hessenberg) sum moved to
  [combinatorial-games](https://github.com/vihdzp/combinatorial-games) (`NatOrdinal`). `Hessenberg`
  defines it independently, inside Mathlib, through Cantor normal form; the two definitions are
  not proved equal here.
- 🪜 **Ordinal notations below `ε₀`.** Mathlib proves that its normal notations are well founded
  (`NONote.lt_wf`), but its order and normal form on `ONote` are defined through
  `ONote.repr : ONote → Ordinal`, so the proof uses `Classical.choice` (through `Ordinal.lt_wf`);
  so do `ONote.opow` and the core lemma `Nat.pow_lt_pow_right`. `Gentzen.Acc` and
  `Gentzen.TwoPow` redo well-foundedness, transfinite induction, `2^α` and the inequalities of
  Gentzen's cut elimination on a syntactic order and normal form, depending on `propext` only, and
  prove that they agree with Mathlib's (the bridge uses choice). Gentzen's consistency proof itself
  is not formalized here; it has been formalized in Coq by Bryce and Goré (arXiv:2603.00487).
- 📈 **Real special functions.** Mathlib defines `Real.artanh` but, at the pinned commit, has no
  derivative lemma for `artanh` or `tanh`; `CardyPDI.hasDerivAt_artanh` derives the first from
  `Real.artanh_eq_half_log`, and `RGFlow.rg_flow_tanh` uses `tanh = sinh / cosh`. The two-variable
  AM-GM step of `CriticalExponents` is Mathlib's `two_mul_le_add_of_sq_le_mul`, and three of its
  closed forms are instances of `div_mul_cancel₀` and `one_div_mul_cancel`, proved in one line.
  The files in `Analysis.TransformerAttention` port the repository
  [lean-taf](https://github.com/karlesmarin/lean-taf) (Lean `v4.30.0-rc2`), which stays as published.
- ⚛️ **Physics.** Mathlib has no physics; the area name follows
  physlib (`Physlib.Particles.StandardModel`), which formalizes the
  Higgs field and potential but, as far as we found, not these SMEFT coefficient identities.
  `HiggsSelfCouplings` is a set of identities in `ℝ`: the field-redefinition pieces are inputs,
  not derived, and the leading-order identities are consistent with the geometric SMEFT of
  Helset, Martin and Trott (arXiv:2001.01453) and not claimed as new. It and `GammaMobius` port
  two more files of lean-taf. `AllOrdersSelfCouplings` ports `smeft-lean` (Lean `v4.27.0`); there
  the `δκₙ` are rational functions of `α` taken as input, and only the identities between them are
  proved. `GaugeHiggsUnification` collects the certificates of a series of notes on
  six-dimensional `SU(4)` and `SU(7)` gauge-Higgs unification: finite integer checks by `decide`,
  a bialternant over Mathlib's `LaurentPolynomial` (Mathlib has no Schur polynomials), and counts
  over `Finset`; the physical inputs (weights, species vectors, gauge seeds) are data, not derived.
  `SpinPeriod` and `U2Example` are integrality criteria for quadratic forms on cocharacter and
  period lattices, for the axion-gauge couplings of Choi, Forslund, Lam and Shao
  (arXiv:2309.03937) and the anomaly coefficients of Monnier, Moore and Park (arXiv:1711.04777);
  the dictionary from characteristic classes to these forms is an input.
- 🌳 **Rooted trees and Hopf algebras.** Mathlib's `RootedTree` (`Mathlib.Order.SuccPred.Tree`) is
  a tree given by its ancestorship order on a carrier type; it has no cuts, no planar structure
  and no isomorphism classes, so `ConnesKreimer` and `RungeKutta` use an inductive type of planar
  trees instead. The `Coalgebra`, `Bialgebra`, `HopfAlgebra`, `MonoidAlgebra`, `RingQuot` and
  convolution (`WithConv`) of Mathlib are used as they are; Mathlib has no Hopf algebra of trees.
  These files port [connes-kreimer-lean](https://github.com/karlesmarin/connes-kreimer-lean),
  [runge-kutta-order-conditions-lean](https://github.com/karlesmarin/runge-kutta-order-conditions-lean)
  and [airy-bouncer-lean](https://github.com/karlesmarin/airy-bouncer-lean) (Lean `v4.30.0-rc2`),
  which stay as published; the adaptation of `ConnesKreimer` to `MonoidAlgebra` as a structure
  follows the port of the same code in [lean-pool](https://github.com/LeanPool/lean-pool).
- 📐 **Power-series logarithm.** Mathlib has `PowerSeries.logOf`, `logOf_exp` and
  `derivative_log_mul_one_add_X`; the original `logOf_exp` and `(1 + X) · (log(1 + X))' = 1` are
  therefore not ported. `LogMul` adds the additivity `logOf_mul` and the power law `logOf_pow`.
- 〰️ **Airy functions.** Mathlib has no Airy functions and no Sturm comparison theorem; `Airy.Basic`
  builds the oscillation argument from Rolle's theorem and the intermediate value theorem.
- 🎼 **Music theory.** Mathlib has no music theory. The Fourier files use Mathlib's discrete
  Fourier transform `ZMod.dft` (`Fourier.Ahat` is `ZMod.dft` of the indicator, and
  `CyclicHuddling.Ahat_eq_dft` identifies the set-sum form with it); `InversionDFT`,
  `CycleGraphSpectrum` and `TonnetzCompleteness` work with the characters `j ↦ stdAddChar (j * k)`
  as vectors and obtain their basis from `ZMod.dft` (`dftChar_eq_smul_invDFT`); Mathlib's
  `ZMod.dft_comp_neg` is the transform-level form of `InversionDFT.inv_dftChar`. `Matrix.circulant`,
  `SimpleGraph.cycleGraph`, `DihedralGroup` and `Subgroup.centralizer` are used as they are; we did
  not find in Mathlib that the centralizer of a transitive action is semiregular, which
  `NeoRiemannian` proves for its use. [Prismriver](https://arxiv.org/abs/2606.19936) (Aniva–Wang) is a
  Lean 4 library of music theory; the overlap with it was not audited. The censuses of
  `AllPairsEvenness` range over all `k`-subsets of `ℤ/12`; they are checked by `decide` in the kernel
  on a bitmask encoding, with a proved bridge to the `Finset` statements. These files port the
  repository [music-math](https://github.com/karlesmarin/music-math) (Lean `v4.30.0-rc2`), which stays
  as published; there the censuses used `native_decide`.
- 📉 **Real roots.** Mathlib has Descartes' rule of signs (`Polynomial.signVariations`,
  `Polynomial.roots_countP_pos_le_signVariations`), sign variations of lists (`List.signVariations`)
  and the algebra of the Sturm sequence (`Polynomial.sturmSeq`), but not Sturm's theorem, the
  Budan–Fourier theorem, virtual roots or Newton's inequalities. `Sturm` keeps its own chain and
  proves that it is `Polynomial.sturmSeq` for `p ≠ 0` (`sturmAux_eq_sturmSeq`) and that its count is
  `List.signVariations` of the values (`signVarAt_eq_signVariations`). Sturm–Tarski and Budan–Fourier
  are formalized in Isabelle/HOL by Li and by Li–Paulson. These files port part of the repository
  [godsil-gutman-lean](https://github.com/karlesmarin/godsil-gutman-lean) (Lean `v4.30.0-rc2`), which
  stays as published.
- 🔗 **Matching polynomials.** Mathlib has matchings as subgraphs (`Subgraph.IsMatching`) but no
  matching polynomial, path tree, Godsil–Gutman identity or Heilmann–Lieb theorem. `MatchingPolynomial`
  counts matchings as sets of pairwise disjoint edges; it uses Mathlib's `SimpleGraph.sum`,
  `deleteIncidenceSet` (vertex deletion keeps the vertex, isolated), Gershgorin, and
  `Matrix.IsHermitian.splits_charpoly` (of which `MSS.charpoly_symmetric_realRooted` is a one-line
  corollary). The files port the matching-polynomial part of godsil-gutman-lean.
- 🕸️ **Ihara zeta and the matrix-tree theorem.** Mathlib has the Laplacian, the degree matrix
  (`SimpleGraph.degMatrix`, used by `Ihara.Bass`), the unoriented incidence matrix and walk counting
  by powers of the adjacency matrix of a simple graph, but no Cauchy–Binet formula, oriented incidence
  matrix, matrix-tree theorem, Hashimoto operator or Ihara zeta function. `WalkCount` is the analogue
  of `adjMatrix_pow_apply_eq_card_walk` for directed relations. The resolvent series, Jacobi's formula
  and Newton's identity used by `Ihara` are those of `LinearAlgebra.Matrix.Charpoly.Jacobi`, and the
  diagonal adjugate entry is `Matrix.adjugate_apply_self_eq_det_submatrix`.
- ∿ **Dilogarithm and quantum speed limits.** Mathlib has no polylogarithm, Clausen function or
  Catalan's constant; `Dilogarithm.Clausen` derives the real part on the circle from Mathlib's
  Fourier expansion of the Bernoulli polynomials (`hasSum_one_div_nat_pow_mul_cos`) and
  `Li₂ 1 = π²/6` from `hasSum_zeta_two`. Mathlib has no quantum mechanics; `SpeedLimit` states the
  bounds for a discrete spectral measure with real sums. Eneström–Kakeya and Fejér–Jackson were not
  found in Mathlib.
- 🧩 **Permutation groups, transversals, colorings.** `Separation` applies Mathlib's B. H. Neumann
  covering lemma (`Subgroup.exists_index_le_card_of_leftCoset_cover`); `DeBruijnErdos` applies
  Mathlib's Rado selection principle (`Finset.rado_selection`, whose docstring cites de Bruijn–Erdős)
  but Mathlib does not state the coloring theorem; `Transversal` builds a Mathlib `Matroid` from
  `IndepMatroid` and Hall's theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`);
  `Docagne` extends Mathlib's `Chebyshev.S_sq_add_S_sq`. Mathlib has no distinguishing numbers or
  transversal matroids.
- 🎲 **Gaussian mixtures.** Mathlib has the Gaussian, exponential and Gamma densities
  (`gaussianPDFReal`, `exponentialPDFReal`, `gammaPDFReal`), the Gaussian moment generating function
  and variance, and Fubini's `integral_prod_mul`, all used here; it has no Laplace or Student-t
  distribution and no mixture identities.
- 📚 **Multisets.** `JakobsOrder` builds on Mathlib's Dershowitz–Manna order
  (`Multiset.IsDershowitzMannaLT`) and characterizes it, on a linear order, as the lexicographic
  order from the largest element.
- 🔢 **Character sums and digit recursions.** Mathlib has Dirichlet characters, `legendreSym`,
  `jacobiSym` and the subset sums `Finset.subsetSum` (which `SubsetSumsAndRows.SS` is, by `abbrev`),
  but no generalized Bernoulli number `B_{1,χ}` and no value of a Dirichlet `L`-function at `s = 0`
  for odd `χ`; `WeightedHalfSum` takes `B_{1,χ} ≠ 0` as a hypothesis where it is needed. The
  certificates of `NoZeros` are checked by `decide +kernel`, with a proved bridge from the
  computable symbol to `legendreSym`.
- 🔢 **Orders generated by conjugates.** Mathlib has orders and `AddSubgroup.relIndex` (with
  `relIndex_eq_natAbs_det`, used for the indices), but no theory of the order generated by the
  conjugates of an algebraic integer. `InvariantOrders` works in abstract models (a domain with
  ring endomorphisms permuting the conjugates and "fixed ⇒ integer"; coordinates in `ℚ⁴`); the
  triangular basis of the order is an explicit hypothesis (`Louboutin.Triang`). Mathlib has no
  Dedekind sums; `DedekindSum` proves reciprocity directly.
- 📐 **Mahler bases.** Mathlib has Mahler's theorem for continuous functions on `ℤ_[p]`
  (`NumberTheory.Padics.MahlerBasis`) and forward differences `fwdDiff`; `MahlerBasis` works with the
  finite basis of `ZMod N → K` instead. `AbelZero` uses Mathlib's Gauss sums
  (`gaussSum_mulShift_of_isPrimitive`); `B_{1,χ}` is defined there and reused by `WeightedHalfSum`.
- 🧮 **Coefficient rings.** Mathlib has `Polynomial.restriction` (a polynomial over the subring
  generated by its coefficients), `Polynomial.toSubring` and `map_divByMonic`, used by
  `CoefficientRing.Division`. Mathlib's `QuadraticAlgebra.trace` is defined as `2 re + b im`;
  `Quadratic.trace_quadraticAlgebra` proves that `Algebra.trace` equals it, which we did not find
  in Mathlib.

## 🧾 How the certificates are checked

Large integer facts (determinants of `9×9` matrices, finite tables) are proved with `decide` in the kernel, never with
`native_decide`. A determinant is not expanded: the file provides a factorization `L · M.submatrix σ σ = U` with `L`
lower and `U` upper triangular, and a general lemma (`det_eq_of_certificate`) turns it into `det M`. Checking the
certificate is a matrix multiplication.

## ➕ Adding a formalization

0. 🔎 Check that it is not already formalized: Mathlib (by name, by type pattern with
   [Loogle](https://loogle.lean-lang.org), and by meaning), the Mathlib Archive, other Lean libraries on GitHub, and
   the Isabelle [AFP](https://www.isa-afp.org). If it exists, use it and cite it; if a weaker version exists, say in
   the docstring what is added.
1. Put the file under `Formalizations/<Area>/<Topic>.lean`, following Mathlib's area names.
2. Write it as Mathlib does:
   - the copyright header;
   - `module`;
   - `public import` of the Mathlib modules it needs (never `import Mathlib`);
   - a module docstring `/-! # Title … ## Main results … ## References -/`;
   - `@[expose] public section`.
3. Add its main results to `FormalizationsTest/Axioms.lean`, and the import to `Formalizations.lean`.
4. `lake build` (no warnings) and `sh scripts/check_axioms.sh`.
5. Update this README: a row in the contents table, the count of main results, and the section on the relation to
   Mathlib when relevant.

## 📜 License

Carles Marín (investigador independiente, karlesmarin@gmail.com).
Apache 2.0, as Mathlib. Written with Claude (Anthropic) as an AI assistant; every statement is machine-checked.
