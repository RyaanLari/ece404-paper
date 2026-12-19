# ECE 404 — Quantum Information Processing

**Classical simulation of a 38-qubit system**

University of Illinois Urbana-Champaign · [Fall 2026 course page](https://quantum-entangled.ece.illinois.edu/ece-404-quantum-information-processing-fa-2026/)

**[Read the paper review and extension (PDF, 20 pages)](ECE404_Paper_Review.pdf)**

The review covers pages 1–7, the 38-qubit investigation starts on page 8, and the proofs begin on page 13.

**Article under review** · Johnnie Gray and Stefanos Kourtis, [*Hyper-optimized tensor network contraction*](https://doi.org/10.22331/q-2021-03-15-410), *Quantum* **5**, 410 (2021).

Gray and Kourtis study how to evaluate a tensor network efficiently. This project asks a related question about energy estimates.

**If an energy estimate only needs to be accurate to 0.01, can a simulator safely skip an expensive term?**

The two inputs below have one ebit of entanglement across every cut between neighbors. Changing how often a bit flips along the chain changes which shortcut works.

| Flip probability | Reference contribution | What the simulator can safely do |
| --- | ---: | --- |
| 0.001 | 0.210709 | Keep just two bit strings. Their estimate is 0.212005, with error below 0.007996. |
| 0.30 | 0.000006275 | Return zero. Cancellation guarantees an error below 0.008701. |

## Run the two examples

You only need Python 3.12 and NumPy for the examples. The commands below install the tested NumPy version.

```sh
git clone https://github.com/RyaanLari/ece404-paper.git
cd ece404-paper
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python experiment.py --t 0.001
python experiment.py --t 0.30
```

Using the ZIP? Open the extracted folder and start at the virtual environment step. For Windows PowerShell, use `py -3.12 -m venv .venv` and `.\.venv\Scripts\Activate.ps1`.

### How to read the output

The first bit is equally likely to be 0 or 1. Each subsequent bit flips relative to the previous bit with probability `t`. Start each string with a positive sign. Each [graph edge](verification/graph38.txt) with a 1 at both ends reverses it. The target is 0.22 times the probability-weighted mean sign.

The **tail bound** limits the error from keeping only the two no-flip strings. The **cut bound** limits the error from returning zero. A result of `certified` guarantees the requested accuracy. Try `python experiment.py --t 0.10` to see why `inconclusive` matters. Both bounds exceed 0.01, yet the reference value shows that returning zero works.

### Change the input

A mask applies an X gate to each listed qubit. Qubits are numbered from 0 on the left. Omitting `--mask` leaves all qubits unchanged. The argument `--mask 0` flips the first qubit.

```sh
python experiment.py --t 0.001 --mask 0
python experiment.py --t 0.001 --mask 0,1
```

The first estimate is zero. The second is about −0.212005. The mask moves the probability to a different pair of strings while preserving entanglement. The exact reference calculation in this program applies only to unmasked inputs.

## Reproduce the results

Run these commands from the repository root with the virtual environment active. Leave Python assertions enabled.

| Goal | Command | What to expect |
| --- | --- | --- |
| Check the main calculations | `python reproduce.py` | Matches [checks.txt](verification/checks.txt), checks 24 small graphs and 154 chain cuts, verifies one rank-14 order and checks the twelve-draw calculation. |
| Recreate the unmasked sweep | `python experiment.py --csv > sweep.csv` | 501 points from 0 to 0.5. For Table 2, cap the raw `cut_bound` at 0.22. The exact thresholds in Figure 4 come from the first command. |
| Verify the bound across all orders | `python reproduce.py --full` | Adds a C++17 search. Allow several minutes. The search output should match [width38.txt](verification/width38.txt). |

The full search needs GCC or Clang. Set `CXX` to the compiler path if necessary. The [numerical methods guide](verification/README.md) explains how the search rules out all orders with maximum cut rank below 14.

### Why does the paper also report a bond dimension of 4,080?

With a known mask, the simulator picks two entries for one input. The **4,080** lower bound concerns the size of one fixed matrix product operator that must work across the entire family. It places no lower bound on the time to answer one query.

The operator must be Hermitian, with open boundaries and a fixed qubit order. Its expectation must be accurate to 0.01 for every mask and every `0 < t ≤ 0.001`, with or without a final Z gate on site 0.

## Check the Lean proofs

Install [Elan](https://github.com/leanprover/elan) or use the pinned Lean 4.19.0 toolchain. From the repository root, run

```sh
cd lean
lake build
lake env lean Audit.lean
```

The audit checks the axiom dependencies of 34 results and compares all 342 edges against the graph file. The [Lean guide](lean/README.md) links each claim to its theorem and explains the assumptions.

## From the paper to the code

| Appendix | What you can verify |
| --- | --- |
| A · Entanglement | [Small-chain tests](verification/direct.py) and [normalization identities](lean/ECE404/Boundary.lean) support the one-ebit derivation. |
| B · Error bounds | Lean verifies the [two-string estimate](lean/ECE404/Tail.lean) for rational flip probabilities up to 0.001 and [cancellation](lean/ECE404/Cancellation.lean) at 0.30 for every mask. |
| C · Sampling and numerical checks | [Integer sign counts](verification/check.py) locate both thresholds. [Sampling.lean](lean/ECE404/Sampling.lean) bounds the success probability of the ordinary twelve-draw mean at 0.30 by 924/4096. |
| D · Bond dimension | The [C++ search](verification/width.cpp) establishes the rank-14 result over all orders. [Numbers.lean](lean/ECE404/Numbers.lean) checks the final rounding to 4,080 given the inequality in Eq. (16). |

## Project background

This repository covers the AI-driven extension. ChatGPT and Codex were used in Meridian to construct the example and develop the numerical checks. The Lean proofs were written for ECE 404.
