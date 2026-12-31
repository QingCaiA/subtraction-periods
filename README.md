# Outcome and Grundy periods in subtraction games

[中文](README.zh-CN.md)

The least eventual period of the Sprague–Grundy sequence can exceed that of the win/loss sequence. The two studies below fix different quantities in a one-heap game.

| Study | Result and scope |
| --- | --- |
| [Four move sizes](FourMoves/README.md) | For each integer m ≥ 2, four moves can be chosen under normal play so that the Grundy period is m times the outcome period. The report also gives the exact starting indices. |
| [Wall and sink rules](#base-results) | Under either rule, 4 is the smallest outcome period permitting a longer Grundy period. The same construction realizes periods 4 and 4k under both rules for every positive integer k. |

<details>
<summary>Study notes, verification scope and version history</summary>

## [Every integer above one as a Grundy-to-outcome period ratio with four subtraction moves](FourMoves/README.md)

四种步长减法博弈的整数周期比与精确起点

In normal play on one heap, take integers m ≥ 2 and k ≥ 2m and the subtraction set {k, k + m, 3k − 1, 3k + m}. Write P = 4k + m − 1. For integers N ≥ 0 and d > 0, the outcome sequence satisfies o(n + d) = o(n) for all n ≥ N if and only if P divides d and N ≥ 3k. For the Sprague–Grundy sequence, the corresponding condition is that mP divides d and N ≥ P + 1. Thus the ratio of the least eventual Sprague–Grundy period to the least eventual outcome period is m, including even m. Earlier work cited in the notes covers particular ratios and families of odd ratios.

This software supplement contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

[数学报告](FourMoves/数学证明.md) · [Verification](FourMoves/验收.md) · [Previous snapshot](https://github.com/QingCaiA/subtraction-periods/tree/b50bdff0590185d6b3178c471f200124d910fc2d)

</details>

## Base results

**Literature update · 24 December 2026.** In a later preprint, [Richard M. Low, Theorem 1.1](https://arxiv.org/abs/2612.36820v1), proves equality of the least eventual outcome and Grundy periods for ordinary normal play with at most three moves. Four moves can break equality. The threshold 4 here measures the least outcome period allowing separation. The simultaneous construction also treats the sink rule.

[中文摘要](README.zh-CN.md) · [Proof and statement map](PROOF.md) · [Prior work and search limits](PRIORITY.md) · [Kernel transcript](verification.txt)

**For every positive integer $k$, a single set of at most nine moves gives least outcome period $4$ and least Sprague–Grundy period $4k$ under both terminal rules.** Four is the smallest outcome period allowing any separation under either rule. See [`joint_spectrum`](Subtraction.lean#L27) and [`threshold`](Subtraction.lean#L44).

In a one-heap subtraction game, the players alternate removing a number of tokens chosen from a fixed finite set of positive integers. Under the **wall** rule one may remove at most the heap size. Under the **sink** rule one wins by making the heap nonpositive. The outcome records who can win. The Sprague–Grundy (SG) value is the smallest nonnegative integer absent from the options' values. A zero indicates a loss for the player to move. Throughout this note, periods are least positive *eventual* periods unless stated otherwise.

For $k\ge 11$, take the following set, with $p=4k$.

$$
S_p=\{2,3,9,11,15,17,19,21,p-2\}.
$$

| Rule | Outcome period | SG period | First periodic heap for outcomes | First periodic heap for SG |
|---|---:|---:|---:|---:|
| Wall | 4 | $p$ | 26 | 39 |
| Sink | 4 | $p$ | $p+25$ | $2p+36$ |

The [joint family theorem](Subtraction/Simultaneous.lean#L205) proves all four onsets are minimal. The [small certificates](Subtraction/Simultaneous.lean#L371) complete the result for $1\le k\le10$ using other move sets. The [positive-heap statement](Subtraction.lean#L102) records a win as true, starting at heap one.

## Fix every single outcome

Under the wall rule, fix the losing heaps to be exactly

$$
P=\{0,1,4,16\}\cup\{24,28,32,36,\ldots\}.
$$

As the finite move set varies, [the possible SG periods](Subtraction/Spectrum.lean#L255) are **all positive multiples of four except eight**. Even with this entire win/loss record fixed, the SG period is unbounded. The [large witnesses](Subtraction.lean#L58) keep both first periodic heaps fixed at 21 and 30. A [general exclusion](Subtraction/Exclusion.lean#L89) explains the missing eight.

Under the sink rule, [fixing even an outcome tail start and period](Subtraction/Finite.lean#L96) leaves only finitely many possible least SG periods. A positive losing heap already bounds every move.

## Scope and history

Althöfer and Bültermann asked for extreme separations in [their 1993 preprint](https://www.math.uni-bielefeld.de/sfb343/preprints/pre93003.ps.gz), p. 12, question (ix). Flammenkamp had already established unbounded ratios at outcome period four in wall play. Pan also obtained unbounded ratios by adding one move to a fixed base. [The priority review](PRIORITY.md) compares these constructions with the joint result and the fixed-outcome classification, and identifies several known ingredients.

These are structural results on the extremal question. The paper does not optimize the number of moves, maximize the ratio subject to a largest-move bound, or classify the spectra for every outcome sequence. No worldwide priority or first formalization is asserted.

## Reproduce

Use [elan](https://github.com/leanprover/elan) with the pinned Lean 4.36.0 toolchain. The only Lean library dependency is the bundled standard library. Node.js is optional for the combined verifier.

~~~sh
git clone https://github.com/QingCaiA/subtraction-periods.git
cd subtraction-periods
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh -v Subtraction
~~~

Run `node verify.mjs` for a clean source copy, file hashes, axiom checks and kernel replay. Add `--record` to write the transcript after success. The [verification notes](PROOF.md#verification) describe the trust boundary.

AI-assisted research note prepared with OpenAI Codex, 12 December 2026. The Lean proofs were kernel-checked. The mathematical interpretation and priority assessment have not been peer reviewed.
