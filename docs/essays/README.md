# Essays

Long-form explanations of ros-contract, written for engineers rather than as
reference material.

- **From Proofs to the Platform**
  ([`from-proofs-to-the-platform.typ`](from-proofs-to-the-platform.typ),
  compiled to [`from-proofs-to-the-platform.pdf`](from-proofs-to-the-platform.pdf)):
  the real-time theory of ros-contract, from traces and contract keys through
  response-time analysis, the ROS 2 executor, composition across cores,
  monitors and the FTTI, and sustainability, to the certificate pipeline in
  which rta-check tests a build's numbers. Each theorem names its Lean
  declaration and file in a footnote.

## Rebuilding the PDF

The essay uses only Typst's built-in features and fonts that ship with Typst
(Libertinus Serif, New Computer Modern Math, DejaVu Sans Mono); no package is
fetched. From the repository root:

```sh
typst compile docs/essays/from-proofs-to-the-platform.typ
```

This writes `docs/essays/from-proofs-to-the-platform.pdf` beside the source.
It was last built with typst 0.15.1. When a theorem it cites is renamed or its
hypotheses change, update the essay and rebuild the PDF in the same change.
