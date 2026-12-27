# Third-party notices

The [Apache License, Version 2.0](Apache-2.0.txt) applies to the following upstream material.

## Excerpt from Mathlib

Copyright (c) 2026 Terence Tao. All rights reserved.

[LogSums.lean](../lean/BBM/Squares/LogSums.lean) contains
`Real.sum_log_eq_log_factorial`, `Real.sum_log_le` and `Real.le_sum_log` from
[Terence Tao’s file on logarithmic sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Sum.lean).
The three statements and proofs match upstream lines 38–40, 49–60 and 67–85.
The excerpt uses the project’s imports and a local section in place of the
upstream module header. It omits the other results and docstrings. The revision of Mathlib
pinned in [lakefile.toml](../lean/lakefile.toml) lacks this file.
