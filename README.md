# Parity Learning Beyond Constant Passes

Lean 4 proofs for *Parity Learning Beyond Constant Passes* by Chunran Zhang.

Each pass reads the same list of independent uniform parity samples in
the same order. For $n\ge 2^{16}$, $P\ge 1$ and
$n+1\le m\le 2^{\lfloor n/1024\rfloor}$, the least space for success
probability at least $2/3$ is $\Theta(n+n^2/P)$ bits.

The construction proves existence in the ordered branching program model.
The decoder uses classical choice to select a solution of the compressed
system. The space bound concerns the number of states and places no
time bound on a transition.

Start with [Model.lean](ParityPasses/Model.lean) and
[Tradeoff.lean](ParityPasses/Tradeoff.lean). The namespace is `ParityPasses`.
The project uses Lean 4.24.0 and the Mathlib revision in
[the manifest](lake-manifest.json).

## Checking the proofs

Install [elan](https://github.com/leanprover/elan) and Git.
Run in the directory containing `lakefile.toml` and `lean-toolchain`.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true --run Audit.lean
```

The first command needs Git and network access for dependencies.
Lake builds [the library root](ParityPasses.lean) with implicit variable
declarations disabled and warnings treated as errors.

[Audit.lean](Audit.lean) reads the local object files as data. It loads
their external dependencies, replays the safe declarations in a fresh
kernel environment and checks the named results. It rejects local axioms,
duplicate declarations and any transitive axiom outside `propext`,
`Classical.choice` and `Quot.sound`. Every source under `ParityPasses/` must
be reachable from the root. Every imported local module needs a source file.
Only the four named executable copies of `walk`, `origin`, `Lower.keep`
and `Krylov.run` are excluded. Their logical definitions are replayed.
A clean build checks 34 named results and replays 673 declarations in
29 modules when followed by the audit. The installed Lean kernel and imported Mathlib libraries are trusted.

## Statements

[Estimates.lean](ParityPasses/Estimates.lean) gives the three named
lemmas with the constants in the paper. The same file states the strict
collision bound on the joint event of a wrong answer and a condition
on the rows. The names are `Estimates.state`, `Estimates.interval`,
`Estimates.orbit` and `Estimates.collisions`.

| Paper | Lean declaration | What it proves |
| --- | --- | --- |
| Abstract | [`Ordered.subquadratic`](ParityPasses/Question.lean) | If $P>0$ and $PS=o(n^2)$, success is at most $2^{-\lfloor n/1024\rfloor}$ for all sufficiently large $n$ and every $m\le2^{\lfloor n/1024\rfloor}$. |
| Theorem 1 | [`sample_threshold`](ParityPasses/Tradeoff.lean) | For $n\ge3$ and $P>0$, some space budget attains success at least $2/3$ exactly when $m\ge n+1$. |
| Theorem 1 | [`space_spec` and `tradeoff`](ParityPasses/Tradeoff.lean) | For $n\ge16$, $P>0$ and $m\ge n+1$, the minimum exists. If also $n\ge2^{16}$ and $m\le2^{\lfloor n/1024\rfloor}$, it lies between $(n+n^2/P)/(1+2^{22})$ and $360(n+n^2/P)$. |
| Theorem 2 | [`Lower.success_bound`](ParityPasses/Lower/Bound.lean) | For $64\le r$, $1024r\le n$, $m\le 2^r$ and $PS\le r^2$, every positive-pass program succeeds with probability at most $2^{-r}$. |
| Corollary 3 | [`Ordered.section25`](ParityPasses/Question.lean) | The asymptotic statement quantifies over the pass function, both real exponents, a constant and all sufficiently large dimensions. |
| Model | [`Ordered.feasible_iff_graph`](ParityPasses/Question.lean) | Bit-labelled scans and sign-labelled paths have the same feasible width and success parameters. |
| Introduction | [`Examples`](ParityPasses/Examples.lean) | The sample range is nonempty. The square-root and linear examples, the converse for linear space and the one-pass collection of unit vectors hold with explicit constants. |

`space` is a natural-number infimum. Its interpretation as the minimum
budget uses the witness from `space_spec`. No claim about its value is
made on an empty feasible set.

## Reading the lower bound

1. [Parity](ParityPasses/Parity.lean) gives the density of a labelled
   sample relative to a uniform pair. [Truncation](ParityPasses/Lower/Truncation.lean)
   defines `Q`, `keep`, `L` and `B`. At time $i$ the weight `keep` tests
   just the prefixes of length less than $i$.
2. [Growth](ParityPasses/Lower/Growth.lean) bounds the second moment
   by orthogonality. In `growth` the linear term has mean zero.
   [Moment](ParityPasses/Lower/Moment.lean) iterates the estimate with
   a fixed test. In `state_bound` the cube of the target likelihood
   compares its third and fourth moments.
3. [Cuts](ParityPasses/Lower/Cuts.lean) describes the prescribed states
   and the three local computations. [First](ParityPasses/Lower/First.lean)
   proves that all three survive up to their endpoints at the first bad
   step. Here `a` and `b` are the lengths of the left and middle pieces.
   The lemma `idle` handles the suffix when there are no active passes.
4. [Factor](ParityPasses/Lower/Factor.lean) proves `joint_eq_product`
   and `firstMass_le`, corresponding to (2) and (3).
   [Pieces](ParityPasses/Lower/Pieces.lean) treats small and large fourth
   moments. [Overflow](ParityPasses/Lower/Overflow.lean) sums over the
   boundary states and the first bad step. The index set has size
   $Pm^2$, allowing every left endpoint and every positive length.
5. [Recovery](ParityPasses/Lower/Recovery.lean) accounts for the single
   possible correct guess on a surviving full tape.
   [Parameters](ParityPasses/Lower/Parameters.lean) substitutes the powers
   of $R$. [Bound](ParityPasses/Lower/Bound.lean) uses output counting
   for $P>R$.

## Reading the upper bound

1. [Samples](ParityPasses/Samples.lean) counts the invertible square
   matrices and pairs secrets when the matrix is singular.
   [Collisions](ParityPasses/Upper/Collisions.lean) charges every error
   of a consistent decoder to a different unordered pair.
   `expected_conflicts` counts collisions exactly. `solve_success`
   applies the count to a decoder of the whole input.
2. [Orbits](ParityPasses/Upper/Orbits.lean) and
   [Rank](ParityPasses/Upper/Rank.lean) count trajectories up to the first
   linear dependence. In [Success](ParityPasses/Upper/Success.lean),
   `orbit_of_density` sums the geometric progression from `orbit_bound`.
   For the algorithm, take the set to be the kernel of the projection.
3. [System](ParityPasses/Upper/System.lean) proves that the table determines
   the compressed equations. `decode` chooses coefficients from that
   table alone. [Passes](ParityPasses/Upper/Passes.lean) proves the pass
   invariants. [Stream](ParityPasses/Upper/Stream.lean) implements each
   pass by reading one row per transition and counts the states in `width`.
   The matrices $\mathcal K$ and $\mathcal O$ in (4) are `K` and `O`.
   The table entry (5) is `line`. The bit count (6) is `bits`.
4. [Bounds](ParityPasses/Upper/Bounds.lean) handles unused rows and passes,
   recording the whole prefix for small $P$. The lemma `one_pass`
   uses the decoder from `solve_success`. The theorem `Krylov.all_passes` supplies
   a space budget and a program together. Use $e=1$ for the upper bound
   in Theorem 1 or $e=8$ for success above $97/100$.

## License

[Apache License 2.0](LICENSE).
