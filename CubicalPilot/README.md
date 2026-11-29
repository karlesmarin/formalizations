# Torus winding as a homomorphism — Cubical Agda pilot

Verified with Agda 2.8.0 and Cubical 0.9 in [CI run 46269928142](https://github.com/karlesmarin/formalizations/actions/runs/46269928142). The workflow checks an import gate, a positive computation, the general homomorphism law and a negative control that must fail with `UnequalTerms`.

`TorusHom.agda` states that, for based torus loops `p` and `q`, the two coordinates of `windingTorus (p ∙ q)` equal the coordinatewise sums of `windingTorus p` and `windingTorus q`. Its proof applies the existing circle theorem `winding-hom` after `congFunct` for each projection of the torus to a circle. `TorusPilot.agda` computes `(1,2)` for `line1 ∙ line2 ∙ sym line1 ∙ line2 ∙ line1`; `TorusPilotNegative.agda` asks for `(1,1)` and is rejected because `2 != 1`.

The Cubical library already defines [`windingTorus` and `ΩTorus≡ℤ×ℤ`](https://agda.github.io/cubical/Cubical.HITs.Torus.Base.html). This pilot adds the explicit composition law, not the fundamental classification. José Caballero proposed the homomorphism formulation and suggested exploring univalence and the structure identity principle. A group-level SIP transport theorem for this torus interface is a separate next step.

The complementary [Isabelle/AFP torus-loop machine](../Isabelle/TorusLoopMachine) checks finite loop words, lifted polygonal routes and a half-turn uniqueness condition for candidate sample lifts. It uses and attributes the AFP entry *Algebraic Invariants of the Circle, Torus, and Punctured Plane*. A [bilingual interactive simulation](https://karlesmarin.github.io/blueprints/reusable/torus/) explains both views and links Reusable jewels as examples of assembling a different mathematical machine.

To reproduce, use the [Cubical torus pilot workflow](../.github/workflows/cubical-torus.yml). It pins Agda `v2.8.0` and Cubical `v0.9` in the commands. Developed with AI assistance.
