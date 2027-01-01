# Agda

Agda developments, kept apart from the Lean and Isabelle parts of this repository. Each folder is self-contained:
its own `Dockerfile` pins the Agda version and its own `comprobar.sh` type-checks the files in a clean copy and runs
the negative controls. The workflow `.github/workflows/agda.yml` runs every folder's check on each push that touches
`Agda/`.

| Folder | What it proves |
|---|---|
| [SmallProbes](SmallProbes/) | No chosen logical codes for the predicates `U → Ω U` on a universe `U`, in MLTT with W-types and small function extensionality, without resizing or truncations (Question 10.5 of Bezem–Coquand–Dybjer–Escardó) |
