# Lean 4 formalization of `../main.tex`

Checks the main result: every finite ample class of VC dimension at most 3 has a
representation map, and hence a proper unlabeled sample compression scheme of size 3.
Lean v4.28.0, Mathlib v4.28.0.

    lake exe cache get
    lake build

This downloads several GB. If another project already has Mathlib v4.28.0 built, this checks
everything against that copy instead, with no download:

    bash check.sh PATH/TO/other_project/.lake/packages

On Windows, use Git Bash. In PowerShell, plain `bash` may start WSL instead, so give the full path:

    & "C:\Program Files\Git\bin\bash.exe" check.sh C:/PATH/TO/other_project/.lake/packages

The build prints the axioms used by `Paper.main_theorem`: `propext`, `Classical.choice` and
`Quot.sound`, the standard ones. There is no `sorry`.

To check that the right statement was proved, it is enough to read the definitions in
`Ample3/Main.lean` before "Transfer", and `main_theorem`. They are written for
`C : Finset (X → Bool)`, independently of the other files.

The formal proof follows the paper:

| Paper | Lean |
|---|---|
| (F1), projections | `shat_restrict`, `Ample.restrict` (Basic) |
| (F1), reductions (one coordinate) | `shat_kr`, `Ample.kr` (Basic) |
| (F1), a shattered `S` has an `S`-cube | `strong_of_shat` (Basic) |
| (F2) | `Ample.side`, `Ample.face` (Basic) |
| (F3) | `F3_step`, `F3` (Basic) |
| Definition 2.1 | `Rep` (Basic); `IsRepMap`, `HasProperScheme` (Main) |
| Lemma 2.2 (a), (b) | `Rep.bijOn` (Basic), `Paper.scheme_of_repMap` (Main) |
| Lemma 3.1 | `closed`; the induction is `geodesic_mem` (Growth) |
| Proposition 3.2, moves (E) and (Q) | `Grows` (Growth) |
| Proposition 3.2, the process ends with `V = C` | `Grows.step`, `grows_all` (Growth) |
| Proposition 3.2, each concept completes at most one set | `new_extend`, `new_square` (Growth) |
| Proposition 3.2, no clash | `pattern_new`, `Sys.insert`, `Grows.sys` (Growth) |
| Proposition 3.2 | `prop_two` (Growth) |
| Theorem 4.1, passing to the projection and to the reduction `C_y` | `LocalSys.restrict`, `LocalSys.reduce` (Local) |
| Theorem 4.1, every multiplicity is 1 | `one_without`, `one_with`, `mult_eq_one` (Local) |
| Theorem 4.1 | `local_rep` (Local) |
| Corollary 4.2, uniqueness of the `T`-cube and of `c_T` | `cube_unique`, `top_unique` (Local) |
| Corollary 4.2 | `extend_unique` (Local) |
| Theorem 4.3 | `Paper.main_theorem` (Main) |

## Differences from the written proof

- Outside `Main.lean`, a concept is its support, a `Finset`, and `Ample C` means |X(C)| = |C|, with
  the empty class allowed. The inequality |C| ≤ |X(C)| comes from Mathlib.
- A path is a first vertex and the list of coordinates it crosses. A geodesic (`Geo`) crosses no
  coordinate twice; `geo_iff` shows that this is the definition in the paper.
- The roots in Proposition 3.2 are built along with the process, one move at a time, instead of being
  read off at the end. They are the same roots.
- The induction in Theorem 4.1 is on a finite set `G` containing all supports, in place of `X`.
- Reductions are taken one coordinate at a time, also for `C_T` in Corollary 4.2.

Not formalized: the statements quoted from the literature in the introduction, the consequences
listed there, and Section 5 (including Proposition 5.1).
