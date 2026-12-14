# Overlap of two pairs in Isabelle/HOL

Two Isabelle2026 sessions that formalize the classification of the maxima of the overlap profile of two pairs, starting from the closed Gram formulas and, in the second session, from the proper-time wave integrals. All own theories carry the copyright header (Carles Marín, AI assistant) and a description of the result or of the check. Both verifiers check these fields before compiling. The sources are released under the [Apache 2.0 license](LICENSE). External Isabelle and AFP theories keep their own authorship and licenses.

Session `GHU_X_Overlap` proves the proposition on the overlap of two pairs from the two closed formulas of the Gram matrix. The physical input is four strictly positive reals: the widths `Gj, Gk` and the splittings `Dj, Dk`. The distance between centers varies with these four numbers fixed. Session `GHU_X_Time` derives the closed formulas from the time-dependent waves and applies the classification to those integrals.

In [GHU_Rational.thy](GHU_Rational.thy), Q is the denominator P²+4W(x−1). In [GHU_Physical.thy](GHU_Physical.thy), K is the positive prefactor Γj Γk (Γj²+Δj²)(Γk²+Δk²)/g⁶. The parameter D of the Gram entry takes both signs and is restricted to D ≥ 0 when maximizing.

## Session GHU_X_Overlap

| Part of the paper | Isabelle result | Scope |
|---|---|---|
| Domain and poles | `ghu_pairs.g_pos`, `diag_pos`, `no_complex_pole`, `ghu_rational.Q_pos` | No denominator of the profile vanishes. The two splittings may coincide and A may be zero. |
| Profile formula | `gram_norm`, `rational_overlap`, `rho_abs_mass` | The norm of the complex entry, divided by the geometric mean of the diagonals, satisfies ρ² = K·F(X(D)) and is even in D. |
| Derivatives | `N_deriv`, `F_deriv` | F(x) = x/Q(x), F′(x) = N(x)/Q(x)² for x ≥ 1. |
| Case δ ≤ 0 | `N_no_turn`, `N_negative_witness`, `single_regime` | N is strictly decreasing, also for δ = 0. A negative value at S+2 suffices to guarantee the crossing if N(1) > 0. The limit N → −∞ stated in the text is not formalized. |
| Case δ > 0 | `split_order`, `N_left`, `N_middle`, `N_right`, `tail_bound`, `N_U`, `threshold` | The zeros of P and the changes of monotonicity of N are ordered. For x beyond the first zero of P, the value of F stays below its value at that zero. |
| Boundary δ = 48 | `threshold_stationary`, `check_threshold` | The derivative of F vanishes at U = S/2+d. At U there is neither a local maximum nor a local minimum. The concrete case u = v = √12 has a single peak. |
| Global maximum | `overlap_unique`, `overlap_aligned`, `overlap_first_root` | There is a unique strict maximum. It is at D = 0 exactly when N(1) ≤ 0. Otherwise X(D) is the first real root of N larger than 1. |
| Local peaks | `rho_peak`, `overlap_classification`, `overlap_two_peaks` | There are exactly two maxima if (u²−4)(v²−4) > 64 and exactly one otherwise. Simple roots are not assumed. |

`peak` is a non-strict local maximum relative to the closed half-line. Its equivalence with the neighbourhood definition is proved in `peak_neighbourhood`, so the left endpoint is included. The passage from x to D uses the continuous inverse functions X(D) = 1+(D/g)² and Y(x) = g√(x−1), also at the endpoint where X′(0) = 0.

The cases `check_AA`, `check_BA`, `check_AB` and `check_BB` realize the four combinations of alignment and number of maxima. `check_zero_at_start` treats the equality N(1) = 0 with A = √5−2 and B = 1.

## Session GHU_X_Time

The second session imports the first one and the entry *Laplace Transform* of the Archive of Formal Proofs (AFP). The computation starts from the products of waves. The expression `exp (t *ᴿ - Complex (w/2) m)` is the exponential of −wt/2−imt. The oscillatory factor is the sine for equal charges (SS) and the cosine for opposite charges (OS). In both cases the second wave is conjugated.

| Step from the waves | Result in [GHU_Time.thy](time/GHU_Time.thy) |
|---|---|
| SS integral | `gram_time_closed` and `gram_time_open` give the complex entry over [0,∞) and (0,∞). Both are `has_integral` statements, hence they include the existence of the integral. |
| SS diagonal | `temporal_diagonal` gives the integral of a wave times its conjugate. It is real and equals Δ²/(2Γ(Γ²+Δ²)). Positivity is proved in `diag_pos`. |
| Normalized overlap | `time_overlap` proves that the quotient defined by three integrals equals ρ for D = \|Mj−Mk\|. `time_overlap_function` gives the equality of functions when the centers are M+D and M. |
| Maxima from the integral | `time_classification` gives a unique strict maximum, its characterization by N and the full set of local maxima. The equality of functions allows the corollaries on alignment, first root and second peak to be applied. |
| OS integral | `os_time_closed` and `os_time_open` replace the product of splittings by 2s²+a²+b² in the numerator, over both time domains. |
| One pair | `os_diagonal` and `single_pair_ratio` give the OS diagonal and the quotient of the SS and OS diagonals, Δ²/(2Γ²+Δ²). |

Γj, Γk, Δj and Δk are assumed strictly positive. The centers may be any reals. One width per pair implements the internal equality of widths. Diagonal propagation and constant acceptance are built into the definition of the integrand. Coherent production and common kinematic factors justify the use of these amplitudes in the physical model. The proof takes the waves as given and leaves out production, flavour mixing, the detector and the classification of the maxima of the OS channel.

Figures, the first-order calibration and the numerical mass examples in eV are outside these proofs.

## Reproduction

### Overlap session

From this folder, with Isabelle2026 installed:

```text
isabelle build -c -j 1 -o threads=2 -o quick_and_dirty=false -d . GHU_X_Overlap
```

This session depends only on HOL.

With Python 3.10 or later, Docker and the local image `makarius/isabelle:Isabelle2026`, run `python -B verificar.py --check`. Without the argument, the receipt [recibo.json](recibo.json) is regenerated. The verifier uses one CPU, two Isabelle threads, 3800 MiB of memory and at most 1900 MiB for Poly/ML. The container runs without network and mounts only temporary copies, read-only.

`GHU_Audit` asks the kernel for the transitive dependencies of the 90 mathematical declarations, by exact name, with `Thm_Deps.all_oracles`. A missing name or an oracle makes the session fail. The program checks that the build finishes and repeats it with two changes on a copy, which must be rejected at the expected lines: asserting that case BA is aligned, and placing two peaks at the equality. The receipt records the SHA-256 hashes of the sources (UTF-8, LF line endings), the image and the results. The ML audit code reads dependencies without generating lemmas.

### Time session

From this folder, with Isabelle2026 and the `Laplace_Transform` session folder of an AFP checkout (we used the cut of 2026-11-06):

```text
isabelle build -c -j 1 -o threads=2 -o quick_and_dirty=false -d . -d /path/to/afp/thys/Laplace_Transform -d time GHU_X_Time
```

To repeat the check in Docker, use `python -B time/verificar.py --check --afp /path/to/afp/thys/Laplace_Transform`. A local Docker volume is required, holding the HOL-Analysis heap of Isabelle2026 and its database for Poly/ML x86_64_32 Linux; select it with `--cache` (default `isabelle_home`). The container reads the volume and the AFP folder read-only and copies the heap to its ephemeral storage. It is limited to 4200 MiB, of which Poly/ML may use up to 2350 MiB. The receipt [time/recibo.json](time/recibo.json) records the hashes of the sources, including the three theories imported from the AFP.

The audit of the second session checks its 19 mathematical declarations by the same criterion as the first. The negative controls omit the conjugation of wave k and remove the factor 2 of the s² term of the OS channel. The second change invalidates both the sum of the fractions and the independent computation of the OS diagonal. The verifier requires the three expected rejections.

## Reused library facts

`Laplace_Transform.Existence.has_integral_cexp_minus_to_infinity` from the AFP is reused at two shifted frequencies. HOL provides `sin_times_sin`, `cos_times_cos`, `cos_exp_eq`, linearity of the integral and invariance under changing a null set. The first session reuses `MVT2`, `IVT'`, `IVT2'`, `derivative_eq_intros`, `cmod_power2` and the HOL results on order, continuity and roots. A search of the local AFP and Mathlib copies did not locate this classification, which does not exclude a published proof under other terminology or outside the copies consulted.
