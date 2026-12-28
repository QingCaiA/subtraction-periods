# Every integer above one as a Grundy-to-outcome period ratio with four subtraction moves

四种步长减法博弈的整数周期比与精确起点

In normal play on one heap, take integers m ≥ 2 and k ≥ 2m and the subtraction set {k, k + m, 3k − 1, 3k + m}. Write P = 4k + m − 1. For integers N ≥ 0 and d > 0, the outcome sequence satisfies o(n + d) = o(n) for all n ≥ N if and only if P divides d and N ≥ 3k. For the Sprague–Grundy sequence, the corresponding condition is that mP divides d and N ≥ P + 1. Thus the ratio of the least eventual Sprague–Grundy period to the least eventual outcome period is m, including even m. Earlier work cited in the notes covers particular ratios and families of odd ratios.

This software supplement contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

Compare [Pan, Theorem 8](https://arxiv.org/pdf/2611.31336v2#page=11) on odd ratios and [Low, Theorem 1.1](https://arxiv.org/pdf/2612.36820#page=2) on three moves.

[数学报告](数学证明.md) · [复现和验收](验收.md) · [Previous archive](https://zenodo.org/records/25115859)

Extract into a clean directory with file bytes preserved. The Lean sources match the checked versions. Public packaging omits private correspondence and local records. Paths, notes, checksums and offline packaging checks have been adapted for distribution. Historical module names identify earlier work. Existing notices are retained.
