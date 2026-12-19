"""Reproduce Part II. Run with --full to include the exhaustive C++ search."""
import argparse
import difflib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

DATA = Path(__file__).resolve().parent / "verification"


def compare(output, filename):
    """Compare content, ignoring platform-specific newline conventions."""
    expected = (DATA / filename).read_text(encoding="utf-8").splitlines()
    actual = output.splitlines()
    if expected != actual:
        diff = difflib.unified_diff(expected, actual, filename, "computed", lineterm="")
        raise SystemExit("\n".join(diff))
    print(f"PASS  Matched verification/{filename}", flush=True)


def all_orders():
    compiler = os.environ.get("CXX") or shutil.which("g++") or shutil.which("clang++")
    if not compiler:
        raise SystemExit("Install g++ or clang++ with C++17 support, or set CXX to its path.")
    graph = (DATA / "graph38.txt").read_text(encoding="utf-8")
    header, edges = graph.split("\n", 1)
    n, m, _, period = map(int, header.split())
    output = []
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp) / ("width.exe" if os.name == "nt" else "width")
        # Do not define NDEBUG. The graph symmetry checks must remain enabled.
        flags = ["-std=c++17", "-O3", "-march=native"]
        subprocess.run([compiler, *flags, DATA / "width.cpp", "-o", exe], check=True)
        subprocess.run([sys.executable, "-B", DATA / "order_test.py", exe], check=True)
        for cap in (14, 13):
            print(f"Checking cap {cap}. Cap 13 can take several minutes.", flush=True)
            start = time.monotonic()
            case = f"{n} {m} {cap} {period}\n{edges}"
            run = subprocess.run([exe], input=case, text=True, stdout=subprocess.PIPE,
                                 check=True)
            output.append(run.stdout)
            print(run.stdout, end="")
            print(f"Elapsed {time.monotonic()-start:.1f} s", flush=True)
    compare("".join(output), "width38.txt")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also compile and run width.cpp")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O, -OO or PYTHONOPTIMIZE to enable assertions.")
    python = [sys.executable, "-B"]
    print("Recomputing the sign polynomial and the 38-qubit examples.", flush=True)
    run = subprocess.run([*python, DATA / "check.py"], text=True, stdout=subprocess.PIPE,
                         check=True)
    print(run.stdout, end="")
    compare(run.stdout, "checks.txt")
    if args.full:
        all_orders()
    else:
        print("Checked the rank-14 order only. Use --full to rule out all rank-13 orders.",
              flush=True)
    subprocess.run([*python, DATA / "direct.py"], check=True)


if __name__ == "__main__":
    main()
