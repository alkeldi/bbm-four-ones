# Third-party notices

The [Apache License, Version 2.0](Apache-2.0.txt) applies to the following upstream material.

## Left to Solve

Left to Solve (https://lefttosolve.com)

Copyright 2026 Guillaume Baud and the Left to Solve contributors.

The definition of `FourOnes.s2` in [BinaryDigits.lean](../lean/BinaryDigits.lean) and the
statement of `FourOnes.main` in [Squares.lean](../lean/Squares.lean) adapt
[huddster2000’s proposed statement](https://github.com/lefttosolve2/open-math-agents/pull/347952).
The namespace and variable names have changed. The proposal is at revision
`58df9567bff8c57d93ac6e2936f2c3e1efce361c`.
See the [upstream notice](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE).

## Mathlib

Copyright (c) 2026 Terence Tao. All rights reserved.

[SimultaneousApproximation.lean](../lean/Squares/SimultaneousApproximation.lean) includes
`Real.sum_log_eq_log_factorial`, `Real.sum_log_le` and `Real.le_sum_log` from
[Terence Tao’s file on logarithmic sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Sum.lean).
The excerpt uses the project's imports and omits the other results in that file.
