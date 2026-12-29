# Odd perfect powers with exactly four binary ones

**Ali Al-Keldi**

As conjectured by Bennett, Bugeaud and Mignotte, the only odd perfect powers with exactly four ones in binary are **27, 169, 225, 2209 and 12321**.

[Paper](paper/bbm-four-ones.pdf) · [LaTeX source](paper/bbm-four-ones.tex) · [Main theorems](lean/BBM.lean) · [Citation](CITATION.cff)

## The result

For $q \ge 2$ and $1 \le a < b < c$, the solutions in positive integers of $y^q = 1 + 2^a + 2^b + 2^c$ are

| Exponent $q$ | Root $y$ | Positions $(a,b,c)$ |
| ---: | ---: | :--- |
| 2 | 13 | (3, 5, 7) |
| 2 | 15 | (5, 6, 7) |
| 2 | 47 | (5, 7, 11) |
| 2 | 111 | (5, 12, 13) |
| 3 | 3 | (1, 3, 4) |

The paper uses [Bennett, Bugeaud and Mignotte, Theorem 2](https://personal.math.ubc.ca/~bennett/BeBuMi-Camb-2012.pdf#page=3) to reduce the problem to $q \le 4$. The square and cube proofs cover all bit positions. Each of the five roots is squarefree and greater than one, so no fourth power occurs.

## Lean statements

[BBM.lean](lean/BBM.lean) gives the classification for arbitrary exponents. It takes `BBM.ExponentBound` as an explicit hypothesis. The proof of that published bound is outside this formalization.

[Statement.lean](lean/BBM/Statement.lean) defines `BBM.Listed y q a b c` by the five rows above. It also defines `BBM.OddPerfectPower n` for odd $n=y^q$ with $y,q\ge 2$. In [BinaryDigits.lean](lean/BBM/BinaryDigits.lean), `BBM.binaryWeight` counts occupied bit positions. The theorem `BBM.binaryWeight_eq_count` identifies this count with the number of ones in the binary expansion.

| Theorem in `BBM` | Result | Uses the bound |
| --- | --- | --- |
| `square_positions_iff` | Ordered square solutions | No |
| `cube_positions_iff` | Ordered cube solution | No |
| `square_iff` | The four odd roots whose squares have four ones | No |
| `cube_iff` | The unique odd root whose cube has four ones | No |
| `classification_of_two_or_three_dvd` | Every exponent divisible by 2 or 3 | No |
| `classification_of_le_four` | All exponents from 2 through 4 | No |
| `classification` | The five tuples with ordered positions | Yes |
| `classification_any_order` | All permutations of the three distinct positive positions | Yes |
| `odd_power_iff` | Pairs $(y,q)$ with $y$ odd and $y^q$ of binary weight four | Yes |
| `four_ones` | The five values of $n$ | Yes |

## Verify the proof

Install [Elan](https://github.com/leanprover/elan) and run the following from the repository root.

```sh
cd lean
lake exe cache get
lake build
```

The project pins [Lean 4.33.1](lean/lean-toolchain), [Mathlib](lean/lakefile.toml) and the [dependency revisions](lean/lake-manifest.json).

To repeat the axiom reports, run `lake env lean BBM.lean` from `lean/`. All ten list only `propext`, `Classical.choice` and `Quot.sound`. Explicit hypotheses such as `BBM.ExponentBound` appear in theorem statements and do not count as axioms. The finite checks run in Lean’s kernel without native evaluation.

## Guide to the proof

The [square](lean/BBM/Squares.lean) and [cube](lean/BBM/Cubes.lean) proofs sieve the three positive positions. For any fixed finite set of odd moduli, a candidate can pass every test by matching the exponents of a genuine power modulo the corresponding periods. We choose further moduli using the first digits at which the exponents differ from a reference triple.

### Squares

[Reduction](lean/BBM/Squares/Reduction.lean) assembles the square proof. [InitialCases](lean/BBM/Squares/InitialCases.lean) and [ResidueFamilies](lean/BBM/Squares/ResidueFamilies.lean) reduce a possible extra solution to three families modulo 5040, with odd $c \ge 2048$.

Section 4.1 treats the exceptional cases by comparison with 31 reference triples. In each case the [character tests](lean/BBM/Squares/ResidueFamilies/CharacterTests.lean) show that agreement persists each time the modulus doubles. This forces equality with the reference triple, whose entries are all below 2048. The lemma `cancellation` in [QuadraticCharacters](lean/BBM/Squares/QuadraticCharacters.lean) handles the repeated residue in Section 4.2.

- [LargestExponent](lean/BBM/Squares/LargestExponent.lean) gives $c \ge 2.8\cdot10^{24}$, even when the pair of equal residues changes with the modulus.
- [SmallExponents](lean/BBM/Squares/SmallExponents.lean) combines [binary](lean/BBM/Squares/BinaryLifting.lean) and [ternary](lean/BBM/Squares/TernaryLifting.lean) tests to prove $a \ge 16$. [Lifting](lean/BBM/Squares/Lifting.lean) supplies the shared congruences.
- [Approximation](lean/BBM/Squares/Approximation.lean) excludes this range. It combines the [gap estimate](lean/BBM/Squares/Approximation/Gaps.lean), the [bound on the middle exponent](lean/BBM/Squares/Approximation/MiddleExponent.lean) and the [size estimates](lean/BBM/Squares/Approximation/Mesh.lean). The [five parameter rows](lean/BBM/Squares/Approximation/Windows.lean) follow the order in Section 6. Only the [last row](lean/BBM/Squares/Approximation/FinalRow.lean) needs a nontrivial common divisor. The [Padé estimates](lean/BBM/Squares/Pade.lean) also enter the initial cases.

### Cubes

[Centers](lean/BBM/Cubes/Centers.lean) applies the [sieve](lean/BBM/Sieve.lean) through period 10080. [Reduction](lean/BBM/Cubes/Reduction.lean) and [DigitTests](lean/BBM/Cubes/DigitTests.lean) reduce every extra solution to a nonzero shift from one of two triples. The [cubic reciprocity proof](lean/BBM/Cubes/Reciprocity/Exchange.lean) converts symbols with varying arguments into tests with fixed moduli.

- The [first ternary digit](lean/BBM/Cubes/FirstDigit.lean) leaves only two digit triples at $(1,3,4)$.
- The [second digit](lean/BBM/Cubes/SecondDigit/Polynomial.lean) gives 54 lifts. The [character calculation](lean/BBM/Cubes/SecondDigit/CertificateProof.lean) and [certificates](lean/BBM/Cubes/SecondDigit/CertificateData.lean) give 13 tests for each lift.
- [Coverage](lean/BBM/Cubes/SecondDigit/Coverage.lean) checks 759,804 states across all lifts. The [proof of the recurrence](lean/BBM/Cubes/SecondDigit/OrbitProof.lean) covers every later level by joining an initial segment to a repeating cycle.

## Paper and citation

The [paper](paper/bbm-four-ones.pdf) cites [version 2.0.0 of the Lean formalization](https://github.com/alkeldi/bbm-four-ones/releases/tag/v2.0.0). To cite the code, use [CITATION.cff](CITATION.cff).

To rebuild the paper, run `pdflatex bbm-four-ones.tex` twice in `paper/`.

## Code credits

The project uses [Lean 4](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4).

[LogSums.lean](lean/BBM/Squares/LogSums.lean) includes three lemmas by Terence Tao from [Mathlib’s logarithmic sums file](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Sum.lean). Its header records the attribution and adaptations.

The proof also uses results from the pinned Mathlib dependency, including Peter Nelson’s [bit indices](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/BitIndices.lean), Michael Stoll’s [Gauss sums](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/GaussSum.lean) and [Jacobi sums](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/JacobiSum/Basic.lean), and results on [Chebyshev functions](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean) by Alastair Irving, Terence Tao and Ruben Van de Velde.

SantaDemolisher proposed adding the [square problem](https://lefttosolve.com/p/odd-squares-four-binary-digits) to Left to Solve. Version 1.0.0 adapted the binary digit count and square theorem statement from [huddster2000’s proposed Lean formulation](https://github.com/lefttosolve2/open-math-agents/pull/347952).

OpenAI Codex assisted extensively with the mathematics, formalization and writing.

## Licensing

Copyright © 2026 Ali Al-Keldi.

- The [Lean code](lean/) is licensed under the [Apache License, Version 2.0](LICENSE).
- The [manuscript](paper/bbm-four-ones.pdf) and its [LaTeX source](paper/bbm-four-ones.tex) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
