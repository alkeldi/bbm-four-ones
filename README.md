# Odd perfect powers with exactly four binary ones

**Ali Al-keldi**

The only odd perfect powers with four ones in binary are **27, 169, 225, 2209 and 12321**. These are exactly the five solutions conjectured by Bennett, Bugeaud and Mignotte.

[Paper](paper/bbm-four-ones.pdf) · [LaTeX source](paper/bbm-four-ones.tex) · [Main theorems](lean/FourOnes.lean) · [Citation](CITATION.cff)

## The result

For $q \ge 2$ and $1 \le a < b < c$, the solutions in positive integers of $y^q = 1 + 2^a + 2^b + 2^c$ are

| Exponent $q$ | Root $y$ | Positions $(a,b,c)$ |
| ---: | ---: | :--- |
| 2 | 13 | (3, 5, 7) |
| 2 | 15 | (5, 6, 7) |
| 2 | 47 | (5, 7, 11) |
| 2 | 111 | (5, 12, 13) |
| 3 | 3 | (1, 3, 4) |

The [square](lean/Squares.lean) and [cube](lean/Cubes.lean) proofs cover all bit positions. All five roots are squarefree and greater than 1, so these proofs also settle every exponent divisible by 2 or 3. For the general case, [Bennett, Bugeaud and Mignotte, Theorem 2](https://personal.math.ubc.ca/~bennett/BeBuMi-Camb-2012.pdf#page=3) gives $q \le 4$. Lean takes that published result as the hypothesis `BBM.ExponentBound`.

| Lean theorem | Scope |
| --- | --- |
| `BBM.square_classification` | The four square roots, using the binary digit count |
| `BBM.cube_classification` | The cube and its three positive bit positions |
| `BBM.classification_of_two_or_three_dvd` | All $q \ge 2$ divisible by 2 or 3 |
| `BBM.classification_through_four` | All $2 \le q \le 4$ |
| `BBM.classification` | All five tuples, given `BBM.ExponentBound` |
| `BBM.odd_power` | The equivalent statement counting the ones in $y^q$, given the same bound |

[`BBM.Listed y q a b c`](lean/FourOnes.lean) records the five tuples. Its first two arguments follow the order in $y^q$.

## Verify the proof

Install [Elan](https://github.com/leanprover/elan) and run the following from the repository root.

```sh
cd lean
lake exe cache get
lake build
```

The project pins [Lean 4.33.1](lean/lean-toolchain), [Mathlib](lean/lakefile.toml) and the [dependency revisions](lean/lake-manifest.json).

To repeat the axiom reports, run `lake env lean FourOnes.lean` from `lean/`. Each lists only `propext`, `Classical.choice` and `Quot.sound`. The finite checks run in Lean’s kernel without native evaluation.

## Guide to the proof

Both proofs sieve the three positive exponents. A candidate can pass every fixed test if its exponents match those of a genuine power modulo the corresponding periods. We choose further moduli using the first digits at which the exponents differ from a reference triple.

### Squares

[BinaryDigits](lean/BinaryDigits.lean) recovers the ordered positions from the digit count. [Reductions](lean/Squares/Reductions.lean) assembles the square proof. [InitialCases](lean/Squares/InitialCases.lean) and [ResidueFamilies](lean/Squares/ResidueFamilies.lean) reduce a possible extra solution to three families modulo 5040, with odd $c$.

- [LargestExponent](lean/Squares/LargestExponent.lean) gives $c \ge 2.8\cdot10^{24}$, even when the pair of equal residues changes with the modulus.
- [SmallExponents](lean/Squares/SmallExponents.lean) combines [binary](lean/Squares/BinaryLifting.lean) and [ternary](lean/Squares/TernaryLifting.lean) tests to prove $a \ge 16$. [Lifting](lean/Squares/Lifting.lean) and [QuadraticCharacters](lean/Squares/QuadraticCharacters.lean) supply the shared congruences and Jacobi symbol tests.
- [SimultaneousApproximation](lean/Squares/SimultaneousApproximation.lean) excludes this range. It shares the [Padé estimates](lean/Squares/Pade.lean) with the initial cases.

### Cubes

[Centers](lean/Cubes/Centers.lean) sieves through period 10080. [Reduction](lean/Cubes/Reduction.lean) and [Routes](lean/Cubes/Routes.lean) reduce every extra solution to a nonzero shift from one of two triples. The [cubic reciprocity proof](lean/Cubes/Reciprocity/Exchange.lean) converts symbols with varying arguments into tests with fixed moduli.

- The [first ternary digit](lean/Cubes/FirstDigit/Conclusion.lean) leaves only two digit triples at $(1,3,4)$.
- The [second digit](lean/Cubes/SecondDigit/Polynomial.lean) gives 54 lifts. The [character calculation](lean/Cubes/SecondDigit/Bridge.lean) and [certificates](lean/Cubes/SecondDigit/Certificates.lean) give 13 tests for each lift.
- [Coverage](lean/Cubes/SecondDigit/Coverage.lean) checks 759,804 states across all lifts. The [proof of the recurrence](lean/Cubes/SecondDigit/OrbitProof.lean) covers every later level by joining an initial segment to a repeating cycle.

## Paper and credits

The paper gives the proof outline and mathematical references. Run `pdflatex bbm-four-ones.tex` twice in `paper/` to rebuild it.

The definition of `FourOnes.s2` and the statement of `FourOnes.main` follow [huddster2000’s proposed Lean formulation for Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/347952).

The square proof includes three lemmas from [Terence Tao’s Mathlib file on logarithmic sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Sum.lean).

The cube proof uses Michael Stoll’s Mathlib results on [Gauss sums](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/GaussSum.lean) and [Jacobi sums](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/JacobiSum/Basic.lean).

OpenAI Codex assisted extensively with the mathematics, formalization and paper.

## Licensing

The [third-party notices](third_party/NOTICE.md) identify the material covered by [Apache 2.0](third_party/Apache-2.0.txt). No license is granted here for the original code or the paper.
