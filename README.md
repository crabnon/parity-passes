# Parity Learning Beyond Constant Passes

How much space can we save by reading the same equations more than once?

## Overview

[Paper (PDF)](paper/parity-learning.pdf) · [LaTeX source](paper/) · [Interactive figure](demo/README.md) · [Lean proofs](lean/) · [Checks](tests/)

A learner sees independent uniform binary vectors paired with their inner
products with a uniform secret of length $n$. Each of the $P$ passes
reads the same $m$ pairs in the same order. The final state determines
the guess.

For $n\ge 2^{16}$, $P\ge 1$ and $n+1\le m\le 2^{\lfloor n/1024\rfloor}$,
the least space for success probability at least $2/3$ is

$$
\Theta\left(n+\frac{n^2}{P}\right) \text{ bits}.
$$

## Installation

The [paper](paper/README.md) builds with TeX Live and latexmk. The finite
checks use only the Python standard library (tested with Python 3.12).

Open [demo/index.html](demo/index.html) locally to explore the cut in
Section 2.2. The figure runs without a build step.

For the proofs, install [Elan](https://github.com/leanprover/elan) and Git.
The [toolchain](lean/lean-toolchain) selects Lean 4.24.0 and the
[Lake manifest](lean/lake-manifest.json) pins Mathlib and its dependencies.

## Reproduction

From the repository root, run

```sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true --run Audit.lean
```

The [audit](lean/Audit.lean) checks 34 named results and replays 673 declarations across
29 modules. The [proof guide](lean/README.md#checking-the-proofs)
explains the trust assumptions and four excluded compiler-generated helpers.

The [additional checks](tests/) cover the paper’s statements, numbered
equations and small examples.

## Results

| Result | Lean statement | Proof |
| --- | --- | --- |
| Theorem 1 · Sample threshold | [`sample_threshold`](lean/ParityPasses/Tradeoff.lean) | [Necessity](lean/ParityPasses/Samples.lean) and [sufficiency](lean/ParityPasses/Upper/Collisions.lean) |
| Theorem 1 · Space–pass tradeoff | [`tradeoff`](lean/ParityPasses/Tradeoff.lean) | [Lower bound](lean/ParityPasses/Lower/Bound.lean) and [block algorithm](lean/ParityPasses/Upper/Bounds.lean) |
| Theorem 2 · Success probability | [`Lower.success_bound`](lean/ParityPasses/Lower/Bound.lean) | [First deletion](lean/ParityPasses/Lower/First.lean) and [recovery](lean/ParityPasses/Lower/Recovery.lean) |
| Corollary 3 · Subpolynomial passes | [`Ordered.section25`](lean/ParityPasses/Question.lean) | [Ordered branching programs](lean/ParityPasses/Question.lean) |

## Citation

Chunran Zhang. *Parity Learning Beyond Constant Passes*. [CITATION.cff](CITATION.cff)

## License

[Apache License 2.0](LICENSE) for the code and proofs. [Scope and dependencies](NOTICE.md).
