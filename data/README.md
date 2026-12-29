# Binary row lists

[cases.csv](cases.csv) specifies the dimension `n` and number of equations
`m` for the [sample threshold calculation](../experiments/threshold.py).
Each dimension uses both the square system and one additional row.

Each case represents all ordered lists of `m` binary rows of length `n`,
including zero and repeated rows, and all binary secrets of length `n`.
They have equal weight. The largest case has 4,096 lists and eight secrets
per list. All inputs are generated locally from these dimensions.
