# Finite checks

Run `./scripts/check.sh` from the repository root to reproduce
[the probabilities](threshold.csv) and [the check counts](checks.txt).
The script compares both files against fresh output and leaves them intact.

## The sample threshold

For fixed rows of rank $r$, exactly $2^r$ label strings occur. A decoder
can guess one secret correctly per string by returning any solution.
The [rank calculation](../src/rank.py) counts row lists starting at rank
zero. Each list of rank $r$ has $2^r$ extensions of the same rank and
$2^n-2^r$ of rank $r+1$. The [experiment](../experiments/threshold.py)
compares this count with direct enumeration of the label strings on
[all six inputs](../data/cases.csv).

| $n$ | $n$ equations | $n+1$ equations |
| --- | --- | --- |
| 1 | $3/4$ | $7/8$ |
| 2 | $43/64$ | $211/256$ |
| 3 | $2619/4096$ | $26251/32768$ |

The first two rows show why the dimension hypothesis cannot simply
be dropped from the sample threshold. At dimension two the 16 row
lists comprise one rank-zero matrix, nine matrices of rank one and
six invertible matrices. The numerator is $1+9\cdot2+6\cdot4=43$.

The dimensions are below the range of the space bound. Small instances
let us exercise the local estimates with actual deletions, ties and
singular matrices. The last check also tests the cutoff for the sample
threshold in Theorem 1.

## The centred increment

[moments.py](../tests/moments.py) tries all $3^8=6561$ functions
$g\colon\mathbb F_2^3\to\{0,1,2\}$ and all sixteen labelled rows.
The quantities $8\Delta$ and $8(1+\mathbb E g)$ are integers. For
each function the code checks the zero mean and second moment used in
Section 2.1. It then tests the binomial estimate before and after averaging
for exponents $0,1,2,3,4,7,8,64$. The coefficient of the quadratic
term is $2^r-1-r$, the stronger bound used inside `binomial_bound`.
The 104,976 increments give 839,808 pointwise tests and 52,488
averaged tests.

## Intervals

[intervals.py](../tests/intervals.py) uses four random two-state programs
with seeds 0 through 3, two-bit secrets, four samples, three passes and
thresholds 1 and 2. A step has a separate transition for each possible
incoming state and labelled row. Half-open intervals use positions
starting at zero.

One computation enumerates all $8^4$ reference tapes and their actual
boundary tuples. A separate recursion enumerates the distributions
with the prescribed entrances. The products of the three reference
counts must equal the direct counts, as the lengths sum to four.
Missing transcripts have reference probability zero. For every secret
the program also enumerates the $4^4$ correctly labelled tapes.
It counts every interval at the first failing step and checks (3)
separately for each secret, before averaging. Integer counts suffice,
since the denominators again agree.

Across all runs, 6,264 interval and transcript classes give 25,056
checks with a fixed secret. The inequality was strict 1,469 times.
There were 5,940 inputs with at least one alarm, including 1,308 ties.
The 7,370 first alarms included 598 with two nonempty outside pieces
on a pass after the first.

## Compressed equations

[blocks.py](../tests/blocks.py) uses $n=3$, $k=2$, $d=3$, $e=1$.
It enumerates all 512 square matrices. For each matrix it directly
tests surjectivity and injectivity by enumerating the images.
Both hold for 288 matrices, of which 162 are singular.
On those matrices the code compares the block products of (5)
with (4) for every coefficient vector and every extra row. The
decoder takes the first matching coefficient vector and performs
the readout recurrence. All 18,432 outputs solve their input systems.
The 2,772 incorrect guesses charge distinct pairs within each system
of rows. There are 2,880 colliding pairs in total on those rows.

## Direct checks of the manuscript statements

The four Lean files import the [proof library](../lean/).
First build the library. Then run the following commands in `lean/`.

```sh
lake env lean -DwarningAsError=true ../tests/Statements.lean
lake env lean -DwarningAsError=true ../tests/Equations.lean
lake env lean -DwarningAsError=true ../tests/Examples.lean
lake env lean -DwarningAsError=true ../tests/Sharpness.lean
```

[Statements.lean](../tests/Statements.lean) checks an `IsLeast` witness
and the sample threshold for both bit and sign labels. It restates the
product bound for sign-labelled paths, covers the empty tape, verifies
$3/4$ success at one extra row with full storage and $97/100$ at eight
extra rows, and checks the quantifiers of the abstract and Corollary 3.

[Equations.lean](../tests/Equations.lean) restates all seven numbered
displays. In (1) the average is over a prefix and one fresh pair.
For (2) and (3) the check keeps the reference mass of the prescribed
tuple. The system in (4) is obtained from the table alone. In (5)
the third component is $UA^i b$ with $b=Ax$. The cardinality of the
state type is two to the power in (6). In (7) the failure probability
is one minus success, and both exponents $-e-1$ and $n-kd$ are integers.
This checks the estimate also when $kd>n$.

[Examples.lean](../tests/Examples.lean) checks the examples on pp. 1–2.
At $P=\lceil\sqrt n\rceil$ the lower bound $n^{3/2}/8388610$ holds at
the largest permitted sample count. The upper bound $720n^{3/2}$ uses
just $n+1$ rows. At $P=n$ the minimum is between $n$ and $720n$. Conversely,
any feasible budget $S\le Cn$ requires $2^{22}CP>n$ in the theorem's range.

The last example tests why the sample restriction matters. With one
pass and $m\ge3n2^n$, the exact minimum at success $2/3$ is $n$ bits.
For $u=2^{-n}$ the unit-vector strategy has error at most $n(1-u)^m$.
Bernoulli's inequality gives $3n(1-u)^m\le(1-u^2)^m\le1$.
Counting the possible guesses proves optimality. This sample count is
only a sufficient condition.

[Sharpness.lean](../tests/Sharpness.lean) proves that the optimal
success probability for two equations in two dimensions is exactly
$43/64$ for any positive number of passes. On each input matrix the
map from correctly guessed secrets to label strings is injective.
A consistent decoder realizes the full image. Lean checks the sum
of the sixteen image sizes with `decide`. The lower bound uses a
six-bit state to store the input, and the upper bound permits any
budget. The theorem `Sharpness.two_rows` deduces that $2/3$ success
is attainable, proving sharpness of the dimension restriction.
