"""Check a compiled width.cpp against every qubit ordering on four small graphs."""
import argparse
from functools import cache
from itertools import permutations
from pathlib import Path
import subprocess


def check_case(exe, n, period, seeds):
    vertices = set(range(n))
    edges = {tuple(sorted(((i + d) % n, (j + d) % n)))
             for i, j in seeds for d in range(0, n, period)}

    @cache
    def cut_rank(left):
        # Count the full binary row space instead of doing Gaussian elimination.
        span = {0}
        for i in left:
            row = sum(1 << j for j in vertices - left if tuple(sorted((i, j))) in edges)
            span |= {x ^ row for x in span}
        return len(span).bit_length() - 1

    def width(order):
        return max(cut_rank(frozenset(order[:k])) for k in range(1, n))

    minimum = min(map(width, permutations(range(n))))
    for cap in range(1, n // 2):
        data = f"{n} {len(edges)} {cap} {period}\n" + "".join(
            f"{a} {b}\n" for a, b in sorted(edges))
        run = subprocess.run([exe], input=data, text=True, check=True,
                             capture_output=True, timeout=10)
        result = run.stdout.splitlines()[-1].split()
        if minimum > cap:
            valid = result == ["lower", str(cap + 1)]
        else:
            order = list(map(int, result[2:]))
            valid = (result[:2] == ["upper", str(cap)] and
                     sorted(order) == list(range(n)) and width(order) <= cap)
        if not valid:
            raise AssertionError(f"n={n} period={period} cap={cap} optimum={minimum}: {result}")
    print(f"PASS  n={n}, edges={len(edges)}, shift={period}, minimum width={minimum}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="path to the compiled width.cpp executable")
    exe = parser.parse_args().binary.resolve()
    # A period of n disables rotation pruning. Complement pruning still applies.
    check_case(exe, 6, 6, [(0, i) for i in range(1, 6)])  # star
    check_case(exe, 6, 1, [(0, 1)])                       # cycle
    # Both eight-vertex cases admit rank-two middle cuts but no width-two order.
    check_case(exe, 8, 2, [(0, 1), (0, 2), (0, 3), (0, 5)])
    check_case(exe, 8, 8, [(0, 2), (0, 4), (0, 6), (1, 3), (1, 4), (1, 6),
                           (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7)])
