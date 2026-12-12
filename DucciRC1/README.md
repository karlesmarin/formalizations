# Ducci with Lean 4.37.0-rc1

This optional build uses Tau Ceti's Chebotarev theorem. It leaves the repository's Lean 4.35.0 lake project unchanged. The two entry points are `Formalizations.Dynamics.Ducci.DucciIIConexiones` and `Formalizations.Dynamics.Ducci.DucciIII`. The first includes the density certificate and the bridge `DucciIIITauCeti`, which supplies the splitting results for lengths five and eight. The second includes the algebraic and conditional results for Ducci III.

## Inputs

Use Python 3.10 or later, Git and an installed Lean executable. The build uses only local files. Supply a trusted, already built Tau Ceti checkout with its Git dependencies in `.lake/packages` as specified by its own `lake-manifest.json`.

| Component | Revision |
| --- | --- |
| Lean 4.37.0-rc1 | `0b77e12952ad39077d80d8bd6b66d601f225c321` |
| Tau Ceti | `f98bd9c3c208db35fc8f57a4d28b8c152fb83008` |
| Mathlib | `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52` |

The required Tau Ceti modules and their dependencies must be available as compiled Lean objects. If preparing a checkout separately, the four Lake targets are

```text
TauCeti.NumberTheory.Chebotarev.PrimeCounting.SplitsCompletely
TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Rat
TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
TauCeti.RingTheory.Ideal.LiesOver
```

## Build

From the repository root, replace `LEAN` with the executable path, `TAU` with the checkout and `OUT` with a new directory outside both repositories.

```sh
python3 DucciRC1/build.py --lean LEAN --tau TAU --check
python3 DucciRC1/build.py --lean LEAN --tau TAU --build OUT --jobs 2
```

The optional `--tau-lib DIR` selects a separate directory containing the compiled `TauCeti/` tree. It defaults to `TAU/.lake/build/lib/lean`. The script verifies the compiler version, the Git revisions and tracked files of the dependency checkouts, and the presence of direct external imports. It relies on the supplied dependency objects having been compiled from those revisions.

The import closure contains 125 local modules. The script selects the 23 files in [variants](variants) by module name and reads the remaining 102 from [the main source tree](../Formalizations/Dynamics/Ducci). Existing third-party source notices and licenses remain with the shared [Formal Papers modules](../Formalizations/Dynamics/Ducci/FormalPapers).

The selected sources go to `OUT/src` and new Lean objects to `OUT/lib`. Every local module is rebuilt with warnings treated as errors. Each included `#print axioms` command must produce a report using only `propext`, `Classical.choice` and `Quot.sound`. The check covers the named declarations, including the two density applications. It does not replay the kernels of the external libraries.
