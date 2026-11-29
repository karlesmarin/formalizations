# Certified torus-loop machine (Isabelle/HOL)

This Isabelle2026 session turns explicit descriptions of based loops on the torus into certified winding pairs in `ℤ × ℤ`. It is an application layer over the [AFP entry *Algebraic Invariants of the Circle, Torus, and Punctured Plane*](https://isa-afp.org/entries/Circle_Torus_Algebraic_Topology.html) by Arthur Freitas Ramos, David Barros Hulak and Ruy Jose Guerra Barretto de Queiroz. The fundamental-group isomorphism and covering-space results belong to that AFP entry.

## What the four theories do

1. `Torus_Word_Machine`: build a loop word from horizontal and vertical turns, inversion and concatenation. `word_degree_correct` certifies its winding pair; `word_homotopy_classification` decides homotopy between two such words by equality of pairs. For example, `h · v · h⁻¹ · v · h` gives `(1, 2)`.
2. `Torus_Geometric_Loops`: accept *continuous real lifts* of the two coordinates, starting at zero and ending at integers `(m, n)`. The projected torus loop has winding `(m, n)` and is homotopic to a word exactly when the pairs agree. A nonlinear lift ending at `(2, −1)` is included.
3. `Torus_Polygonal_Loops`: construct a continuous projected loop from a finite list of **lifted** planar vertices. The endpoint pair is its winding certificate. The example `(0,0), (1/2,1/3), (3/2,−1/4), (2,−1)` gives `(2,−1)`. Equal torus samples can correspond to different windings if their lifts are not supplied.
4. `Torus_Sample_Lifting`: if two candidate lifts have the same initial vertex and each coordinate increment stays strictly within half a turn of the previous lifted vertex, equal projected samples force the lifts to coincide. The strict bound matters: at half a turn there is an ambiguity.

These claims concern words, certified continuous lifts and the polygonal interpolation of lifted vertices. Torus samples of an otherwise unknown curve alone do not certify its winding: the curve could make extra turns between samples. This session does not formalize the proposed link to mixed Hodge polynomials. A separate Cubical Agda draft exists in Curiosity but has not passed typechecking; the verified artifact here is Isabelle/HOL.

## Reproduce

Install Isabelle2026 and a compatible [AFP](https://isa-afp.org/) checkout containing `Circle_Torus_Algebraic_Topology`, `Fundamental_Group_Circle` and `Seifert-Van-Kampen`. From this directory, run:

```sh
isabelle build -d /path/to/afp/thys -D . Torus_Word_Machine
```

Point `/path/to/afp/thys` to the AFP `thys` directory. The local verification on 29 November 2026 used Isabelle2026, compiled all four theories without `sorry`, and rejected an injected false lemma as a negative control. This release contains the four independently readable theories and its `ROOT` file.

Authors of this application layer: Carles Marín and OpenAI. Licensed under BSD-2-Clause. Developed with AI assistance.
