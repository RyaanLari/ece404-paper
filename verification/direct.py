"""Dense small-state checks and exact sampling calculations for Part II."""
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, log, sqrt

import numpy as np


def small_states():
    """Evaluate every basis amplitude before computing any singular values."""
    cuts = 0
    for n in (2, 3, 4, 5, 6, 8):
        words = np.array(list(product([0, 1], repeat=n)))
        for t in (0, .001, .1, .3, .5, .7, 1):
            T = np.array([[sqrt(1-t), sqrt(t)], [sqrt(t), -sqrt(1-t)]])
            psi = T[words[:, :-1], words[:, 1:]].prod(axis=1) / sqrt(2)
            for k in range(1, n):
                # The SVD of the amplitude table gives the Schmidt coefficients.
                A = psi.reshape(2**k, -1)
                sigma = np.linalg.svd(A, compute_uv=False)
                np.testing.assert_allclose(sigma[:2], 1/sqrt(2), atol=1e-12, rtol=0)
                np.testing.assert_allclose(sigma[2:], 0, atol=1e-12)
                # The probability table has a different spectrum.
                P = A**2
                q = t*t + (1-t)**2
                expected = max(t, 1-t) * q**((n-2)/2)
                np.testing.assert_allclose(np.linalg.norm(P, ord="nuc"), expected,
                                           atol=1e-12, rtol=0)
                cuts += 1
    print(f"PASS  Schmidt coefficients and probability norms at {cuts} small-state cuts")


def sampling():
    s, eps = F(11, 50), F(1, 100)
    for tol, risk, count in ((.175, .05, 12), (.01, .01, 5129)):
        assert ceil(2 * float(s)**2 * log(2/risk) / tol**2) == count
    # For t = 0.30 the graph's certified mean lies within [-B, B].
    t = F(3, 10)
    B = s * 2**10 * (1-t) * (t*t + (1-t)**2)**18
    assert B < eps
    # A sample with k positive signs has mean s(2k-12)/12.
    possible = [k for k in range(13) if abs(s*(2*k-12)/12) <= eps + B]
    assert possible == [6]
    p_max = F(comb(12, 6), 2**12)
    assert round(100*p_max, 2) == F(2256, 100)
    print(f"PASS  Hoeffding counts 12 and 5129. Twelve-draw success <= {float(p_max):.2%}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions before running these checks.")
    small_states()
    sampling()
