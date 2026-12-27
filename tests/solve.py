"""Exact labelled resolver counts for n=t*s+1. Pure Python 3, single-threaded.

CLI: python3 -IB solve.py T S F
or pipe the same three whitespace-separated tokens on stdin.
T and S are positive decimal integers, F is a nonnegative binary string.
The three output lines are binary coefficients (degree 0 first), the binary
minimum or NONE, and the binary number of minimum sets, respectively.
"""
import sys


def _fault_limit(bits, t):
    """Return f if f <= t. A longer significant prefix suffices to reject."""
    if not isinstance(bits, str) or not bits:
        raise ValueError("f needs binary digits")
    f = 0
    excess = False
    for digit in bits:
        if digit not in ("0", "1"):
            raise ValueError("f needs binary digits")
        if not excess:
            f = 2 * f + (digit == "1")
            excess = f > t
    return None if excess else f


def _trace(t, n, k):
    """Add each diagonal of A(z)^n, one initial t-bit state at a time."""
    size = 1 << t
    mask = size - 1
    edges = [
        [(((state << 1) & mask) | b, b)
         for b in (0, 1) if state.bit_count() + b >= k]
        for state in range(size)
    ]
    answer = [0] * (n + 1)
    for start in range(size):
        # prev[state][j] counts prefixes with j appended ones.
        prev = [[0] for _ in range(size)]
        prev[start][0] = 1
        for h in range(n):
            nxt = [[0] * (h + 2) for _ in range(size)]
            for state, row in enumerate(prev):
                for dest, b in edges[state]:
                    new = nxt[dest]
                    for j, c in enumerate(row):
                        new[j + b] += c
            prev = nxt
        for j, c in enumerate(prev[start]):
            answer[j] += c
    return answer


def solve(t, s, f_bits):
    """Return ([c_0,...,c_n], least_size or None, number_of_least_sets)."""
    if type(t) is not int or type(s) is not int or t < 2 or s < 1:
        raise ValueError("need integers t >= 2 and s >= 1")
    n = t * s + 1
    L = t + 1
    f = _fault_limit(f_bits, t)
    if f is None:
        return [0] * (n + 1), None, 0
    k = f + 1
    m = (n * k + L - 1) // L
    if k == L:
        coeff = [0] * n + [1]
    elif s == 1:
        # Every window is the whole set. Generate binomial coefficients.
        coeff = [0] * (n + 1)
        c = 1
        for j in range(n + 1):
            if j >= k:
                coeff[j] = c
            if j < n:
                c = c * (n - j) // (j + 1)
    else:
        coeff = _trace(t, n, k)
    return coeff, m, coeff[m]


def _decimal(token):
    if not token or any(c < "0" or c > "9" for c in token):
        raise ValueError("need decimal parameters t, s")
    a = 0
    for c in token:
        a = 10 * a + ord(c) - ord("0")
    return a


def main(args):
    fields = args or sys.stdin.read().split()
    if len(fields) != 3:
        raise ValueError("usage: solve.py T_decimal S_decimal F_binary")
    coeff, m, count = solve(_decimal(fields[0]), _decimal(fields[1]), fields[2])
    print(" ".join(format(c, "b") for c in coeff))
    print("NONE" if m is None else format(m, "b"))
    print(format(count, "b"))


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except ValueError as error:
        raise SystemExit(str(error)) from None
