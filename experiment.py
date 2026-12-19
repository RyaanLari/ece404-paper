"""Compare the two-string and zero estimates for the 38-qubit graph in Part II."""
import argparse
import csv
from fractions import Fraction as F
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from verification import check

N, WEIGHT, TOL = 38, F(11, 50), F(1, 100)


def signs(edges, sites):
    """The mask is a set of sites, numbered 0 through 37 from left to right."""
    def sign(bits):
        return (-1) ** sum(i in bits and j in bits for i, j in edges)
    return sign(sites), sign(set(range(N)) - sites)


def estimates(t, pair):
    p0 = (1 - t) ** (N - 1)
    estimate = WEIGHT * p0 * sum(pair) / 2
    tail = WEIGHT * (1 - p0)
    # check.bound uses 1-t for t <= 1/2. Reflect the argument for the other half.
    cut = check.bound(min(t, 1 - t))
    return estimate, tail, cut


def sweep(coefficients):
    """Write an unmasked grid for Figure 4. check.py verifies the exact brackets."""
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["t", "C0", "two_string", "two_string_error", "tail_bound",
                  "zero_error", "cut_bound", "zero_accurate", "zero_certified"])
    for i in range(501):
        t = F(i, 1000)
        truth = check.value(coefficients, t)
        estimate, tail, cut = estimates(t, (1, 1))
        values = [t, truth, estimate, abs(truth - estimate), tail, abs(truth), cut]
        out.writerow([float(x) for x in values] + [abs(truth) <= TOL, cut <= TOL])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--t", help="flip probability in [0,1], e.g. 0.001")
    mode.add_argument("--csv", action="store_true",
                      help="print the unmasked sweep from 0 to 0.5 in steps of 0.001")
    parser.add_argument("--mask", help="comma-separated sites to flip, e.g. 0,1")
    args = parser.parse_args()
    if args.csv and args.mask is not None:
        parser.error("--csv is for the unmasked case only")

    path = Path(check.__file__).with_name("graph38.txt")
    edges = [tuple(map(int, row.split())) for row in path.read_text().splitlines()[1:] if row.strip()]
    if args.csv:
        return sweep(check.profile(N, edges))

    try:
        t = F(args.t)
    except (ValueError, ZeroDivisionError):
        parser.error("supply a flip probability between 0 and 1")
    if not 0 <= t <= 1:
        parser.error("--t must be in [0,1]")
    try:
        sites = [] if args.mask is None else [int(s) for s in args.mask.split(",")]
    except ValueError:
        parser.error("--mask expects comma-separated site numbers, e.g. 0,1")
    if len(sites) != len(set(sites)) or any(i not in range(N) for i in sites):
        parser.error("mask sites must be distinct and in [0,37]")

    pair = signs(edges, set(sites))
    estimate, tail, cut = estimates(t, pair)
    print(f"t = {t}    mask sites = {sorted(sites)}    tolerance = 0.01")
    print(f"d(z) = {pair[0]:+d}    d(complement) = {pair[1]:+d}")
    print("All decisions use exact fractions. Displayed decimals are rounded.")
    print(f"Two-string estimate = {float(estimate):.12g}")
    for name, bound in [("Tail bound for two strings", tail), ("Cut bound for zero", cut)]:
        status = "certified" if bound <= TOL else "inconclusive"
        print(f"{name} = {float(bound):.12g}    {status}")
    print(f"Bound for zero capped at 0.22 as in the paper = {float(min(WEIGHT, cut)):.12g}")
    if sites:
        print("The reference polynomial applies only to the unmasked input.")
        return
    truth = check.value(check.profile(N, edges), t)
    print(f"Reference C0 = {float(truth):.12g}")
    for name, error in [("Two-string", abs(truth - estimate)), ("Zero", abs(truth))]:
        status = "within tolerance" if error <= TOL else "outside tolerance"
        print(f"{name} error = {float(error):.12g}    {status}")


if __name__ == "__main__":
    main()
