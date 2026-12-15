# Homogeneous SHGH for at least 36 points

This Lean 4 project formalizes the equal-multiplicity case of the
Segre–Harbourne–Gimigliano–Hirschowitz conjecture for $n \ge 36$ very
general points in the complex projective plane.

Start with [the explicit theorem](SHGH36/Explicit.lean). Its statement
uses only Lean and mathlib constants. For the formulation in terms of
global sections, see [SHGH36.lean](SHGH36.lean).

## The theorem

Fix $n \ge 36$. Outside a countable union of proper multihomogeneous
equation loci, the points of every ordered tuple $(P_1,\ldots,P_n)$
are pairwise distinct and satisfy

```math
\dim_{\mathbb{C}}\left(\bigcap_{i=1}^{n} I(P_i)^m\right)_d
= \max\left\{0,\binom{d+2}{2}-n\binom{m+1}{2}\right\}.
```

Here $I(P_i)$ is the homogeneous ideal of the point $P_i$. The left
side is the vector-space dimension of forms of degree $d$ vanishing to
order at least $m$ at each point. The proof establishes that the
complement is nonempty and that **one exceptional set works for all
degrees and common multiplicities** $d,m \ge 0$.

The project also proves strict Nagata inequalities for $n \ge 10$
with possibly unequal vanishing orders. The dimension formula above
concerns a common order.

## Build and verify

Use Git with SHA-256 repository support and a Lean installation managed
by [Elan](https://github.com/leanprover/elan). Run the following commands
in a POSIX shell from the repository root.

```sh
lake build
lake env lean tests/AllAxioms.lean
LEAN_NUM_THREADS=1 lake env lean --run tests/Replay.lean
```

The first command builds the default target `SHGH36`. Lake reads the
dependency revisions from [lake-manifest.json](lake-manifest.json).
The project pins [Lean 4.37.0-rc2](lean-toolchain),
[mathlib](https://github.com/leanprover-community/mathlib4/tree/a7bad5ae42e320dcf36ebf887120108d5239c727)
and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/36c3a6a1a733119b5df3dc6028e26d69ecca6a8c).
The initial build requires access to any dependencies missing locally.

For `v1.1.0`, the [axiom audit](tests/AllAxioms.lean) covered 114 modules
and found only `propext`, `Classical.choice` and `Quot.sound`. The
[kernel replay](tests/Replay.lean) checked 2,024 distinct project
declarations against the imported libraries.

## Reading the proof

| Question | Entry point |
| --- | --- |
| How are the exceptional equations and point ideals defined? | [`homogeneous_SHGH_explicit`](SHGH36/Explicit.lean) |
| How do homogeneous forms give global sections? | [Global sections on the standard opens](SHGH36/GlobalSections.lean) |
| How is the interpolation problem reduced to a rank calculation? | [Jets](SHGH36/Jets.lean) and [the main theorem](SHGH36/Main.lean) |
| Where do the strict intersection estimates enter? | [The valuation argument](SHGH36/Tate.lean) and [its consequences](SHGH36/Consequences.lean) |
| How does the induction work? | [Four-point transfer](SHGH36/Transfer.lean), [the numerical criterion](SHGH36/OuterFinal.lean) and [induction](SHGH36/Induction.lean) |
| How are the finite cases checked? | [The diagram certificates](SHGH36/Diagram.lean) |

## License

Copyright © 2026 hanz-g.

The contents of this repository are licensed under the
[Apache License, Version 2.0](LICENSE). The separate PDF proof guide
is excluded from this license. All rights to the guide are reserved.
