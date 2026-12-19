# What does Lean establish?

For the 38-site sign observable with weight 0.22 and absolute tolerance 0.01, the proofs establish both decisions in the worked example. They also bound the success probability of the ordinary twelve-draw mean. The results apply to all bit masks unless a row specifies the unmasked case.

| Claim | Formal statement |
| --- | --- |
| Keep the two strings | [Tail.accurate38](ECE404/Tail.lean) proves error strictly below 0.007996 for every rational flip probability from 0 through 0.001. |
| Skipping would fail at 0.001 with no mask | [Tail.cannot_skip](ECE404/Tail.lean) proves the true contribution exceeds 0.204. |
| Return zero at 0.30 | [Cancellation.certifies_zero](ECE404/Cancellation.lean) proves the full weighted sign sum has magnitude strictly below 0.008701. |
| Take twelve independent draws at 0.30 | [Cancellation.sample_ceiling](ECE404/Cancellation.lean) proves the sample mean meets the 0.01 tolerance with probability at most 924/4096, about 22.56%. |

## Compile and audit

Use [Elan](https://github.com/leanprover/elan) or supply Lean 4.19.0 and Lake on the path. The project uses the bundled Lean libraries and requires no supplementary packages. From the repository root, run

```sh
cd lean
lean --version
lake build
lake env lean Audit.lean
```

An initial Elan run may download the toolchain pinned in [lean-toolchain](lean-toolchain). To check from scratch, run `lake clean` before `lake build`. The [default target](ECE404.lean) imports every proof module and treats warnings as errors.

The [audit](Audit.lean) checks transitive axiom dependencies for 34 named results. It fails on any dependency outside Lean's standard `propext`, `Quot.sound` and `Classical.choice`, including an admitted proof using `sorryAx`. A separate data check reads [graph38.txt](../verification/graph38.txt) from disk and compares the header and every sorted undirected edge with the instance used in the proofs. Run the audit in the lean directory and keep the verification folder next to it. A successful audit ends with two PASS lines.

## Reading the proofs

**Two strings.** [Tail.lean](ECE404/Tail.lean) gives the copy branch integer weight c and the flip branch weight f. The flip probability is f/(c+f). With k transitions, each starting bit has total path weight (c+f) to the power k. The proof keeps the no-flip path and bounds the sum over all discarded paths by induction. [Instance.lean](ECE404/Instance.lean) constructs the actual graph from 18 seed edges and 19 shifts. [Complement.lean](ECE404/Complement.lean) explains why odd masks cancel the two retained terms and why one sign suffices for even masks.

**Returning zero.** The formal proof works directly with finite integer sums for the specific input at t = 3/10. This is an alternative derivation of the numerical guarantee in Eq. (13).

1. [Cut.lean](ECE404/Cut.lean) checks a binary right inverse for the 18-by-20 crossing matrix. It recovers every possible 18-bit input from its row combination. Thus the original cut has rank 18.
2. [Split.lean](ECE404/Split.lean) factors the masked graph sign into a row sign, a crossing sign and a column sign. [Walsh.lean](ECE404/Walsh.lean) proves orthogonality of distinct crossing patterns and verifies that the word enumeration is exhaustive and has no duplicates.
3. [Weights.lean](ECE404/Weights.lean) assigns weight 7 to each copy and 3 to each flip. Summing squares introduces a factor of 58 per step. [Sums.lean](ECE404/Sums.lean) defines the underlying sums. [Dot.lean](ECE404/Dot.lean) proves integer Cauchy–Schwarz and bounds a bilinear form using orthogonal rows.
4. [Cancellation.lean](ECE404/Cancellation.lean) splits the transition across the cut into 5 plus or minus 2. This produces two bilinear forms. Bounding both gives the 0.008701 result for every mask on the actual graph. The common denominator is 100 × 2 × 10^37, including the 0.22 coefficient and the fair starting bit.

**Twelve samples.** [Sampling.lean](ECE404/Sampling.lean) proves that only six positive signs meet the tolerance when the target magnitude is at most 0.008701. It sums the weights of ordered outcomes and bounds the balanced probability for any rational positive-sign probability. [Cancellation.lean](ECE404/Cancellation.lean) supplies the target bound. This is about the ordinary independent sample mean. Other estimators can behave differently.

## Where the formal checks stop

- [Boundary.lean](ECE404/Boundary.lean) proves the two normalization recurrences and the four entries of the row Gram matrix under explicit algebraic hypotheses. Interpreting them as squared norms and deriving the Schmidt spectrum are linear algebra arguments in the review.
- The finite-sum proof at 0.30 does not cover the entire real interval in Eq. (13). The analytic derivation covers that interval. The [Python program](../verification/check.py) checks the signed polynomial and brackets the two thresholds with exact fractions.
- [Numbers.lean](ECE404/Numbers.lean) checks the integer rounding to 4,080 and 65,266 **given** the required inequality. The reduction from a fixed MPO to a low-rank approximation is an analytic proof. The [C++ search](../verification/width.cpp) establishes the rank-14 result across all orders. The formal rank-18 certificate concerns one particular cut.
- Lean checks the mathematical definitions in this directory. It does not certify the Python or C++ programs, measure runtime savings, or prove a speedup for general quantum circuits.
