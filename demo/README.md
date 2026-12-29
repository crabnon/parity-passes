# One tape, three pieces

Open [index.html](index.html) in a browser. Select a pass and stop just after
the middle piece B. **Read C** completes the pass. **Stop at B** returns to
the cut. **Reset** restores the second pass, with the sequence ABC · AB.

| Pass | At the cut | Reads of A, B, C | After reading C |
| --- | --- | --- | --- |
| 1 | AB | 1, 1, 0 | 1, 1, 1 |
| 2 | ABC · AB | 2, 2, 1 | 2, 2, 2 |
| 4 | ABC · ABC · ABC · AB | 4, 4, 3 | 4, 4, 4 |

The figure illustrates the scan order in Section 2.2 of *Parity Learning
Beyond Constant Passes*. It fixes the cut and shows the visits to each
piece. It does not simulate likelihoods or detect a failed check.
See [Cuts.lean](../lean/ParityPasses/Lower/Cuts.lean) for the boundary
states and [First.lean](../lean/ParityPasses/Lower/First.lean) for the
prefix checks.

## Website preview

From the Crab Canon website checkout, run `npm run demo -- ../parity-passes`.
Check the standalone and embedded views at 320 px, in landscape and on
desktop, in both themes. Use touch and keyboard to change the pass,
complete it, reset and open the explanation.

Adapted from the [Crab Canon interactive figure template](https://github.com/crabnon/research-template/tree/cac63384c3112051a0cecc5e78e77ee829f15466/demo).
The diagram uses HTML and CSS with no external artwork or data.
