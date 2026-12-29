# Parity Learning Beyond Constant Passes

[Read the paper](parity-learning.pdf) · [Main source](main.tex) · [Lean proofs](../lean/)

The [introduction](opening.tex) states the results.
The [lower bound](lower.tex) cuts the tape at the first deletion.
The [upper bound](upper.tex) uses one extra equation and a table of
projected powers. The [references](references.tex) are part of the source.

From the repository root, with TeX Live and latexmk installed, run

```sh
cd paper
SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1 latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
```

The output is `build/main.pdf`. The fixed timestamp makes the PDF
reproducible with the same TeX installation. No bibliography tool is needed.
