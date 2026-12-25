# Ample classes of VC dimension 3 have unlabeled sample compression schemes of size 3

The paper by Kevin Guan, and a Lean 4 formalization of its main theorem:

> **Theorem.** Every finite ample concept class of VC dimension at most 3 admits a representation map, and hence a proper unlabeled sample compression scheme of size 3.

## Contents

- `main.tex`: the paper. Build it by running `pdflatex main.tex` twice.
- `fig_ladder.pdf`, `fig_ladder.py`: Figure 1 and the script that draws it (needs `matplotlib`).
- `lean/`: the Lean formalization. `lean/README.md` matches it to the paper.

## Checking the Lean proof

With [elan](https://github.com/leanprover/elan) installed:

    cd lean
    lake exe cache get   # downloads several GB
    lake build

To use an existing build of Mathlib v4.28.0 instead, see `lean/README.md`.

The final statement is `Paper.main_theorem` in `lean/Ample3/Main.lean`. The proof has no `sorry` and uses only the standard axioms. Section 5 of the paper, including Proposition 5.1, is not formalized.
