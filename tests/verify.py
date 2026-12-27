"""Local cross-check, not a proof of the general result. Same three graphs as first.py.

The reference never uses the short-arc lemma, the t+1 windows, their capacity,
a residue distance formula, or an intersection threshold.  It deletes one
landmark at a time in the subset lattice until two original targets coincide.
"""
import io
import math
from contextlib import redirect_stdout
from pathlib import Path
from runpy import run_path

BASE = Path(__file__).resolve().parent
code = run_path(str(BASE / 'solve.py'))


def reference(n, s):
    # Floyd-Warshall on the original directed graph, all n targets retained.
    d = [[n] * n for _ in range(n)]
    for a in range(n):
        d[a][a] = 0
        for j in range(1, s + 1):
            d[a][(a + j) % n] = 1
    for b in range(n):
        for a in range(n):
            for c in range(n):
                d[a][c] = min(d[a][c], d[a][b] + d[b][c])
    assert all(max(row) < n for row in d)
    bad_after = []
    for mask in range(1 << n):
        landmarks = [i for i in range(n) if (mask >> i) & 1]
        codes = {tuple(d[w][v] for w in landmarks) for v in range(n)}
        if len(codes) < n:
            bad_after.append(0)
        else:
            # A minimum damaging set is nonempty. Try its first member.
            bad_after.append(1 + min(bad_after[mask ^ (1 << w)] for w in landmarks))
    return bad_after


def oracle(n, values, f):
    poly = [0] * (n + 1)
    for mask, r in enumerate(values):
        if r > f:
            poly[mask.bit_count()] += 1
    min_size = next((j for j, c in enumerate(poly) if c), None)
    return poly, min_size, 0 if min_size is None else poly[min_size]


def check_io(t, s, bits):
    output = io.StringIO()
    with redirect_stdout(output):
        code['main']([str(t), str(s), bits])
    vec, minimum, count = output.getvalue().splitlines()
    return ([int(x, 2) for x in vec.split()],
            None if minimum == 'NONE' else int(minimum, 2), int(count, 2))


def audit(t, s):
    n = t * s + 1
    L = t + 1
    values = reference(n, s)
    print(f"n={n},t={t},s={s}: masks={len(values)}, max minimum deletions={max(values)}")
    for f in range(L + 1):
        bits = format(f, 'b')
        expected = oracle(n, values, f)
        poly, m, count = expected
        assert code['solve'](t, s, bits) == expected
        assert check_io(t, s, '00' + bits) == expected
        # Also compare the unaided trace when the solver took a shortcut.
        assert code['_trace'](t, n, f + 1) == poly
        print(f" f={f}  min={m}  count={count}  coeff={poly}")
        if m is None:
            assert f == L and sum(poly) == 0
            continue
        # Construct the lower-bound word, re-label, check in the original graph.
        x = [((j + 1) * m) // n - (j * m) // n for j in range(n)]
        assert set(x) <= {0, 1} and sum(x) == m
        S = sum(x[j] << ((-s * j) % n) for j in range(n))
        assert S.bit_count() == m and values[S] > f
        assert all(poly[j] > 0 for j in range(m, n + 1))
        if m * L == n * (f + 1):
            g = math.gcd(n, L)
            assert (f + 1) * g % L == 0
            assert count == math.comb(g, (f + 1) * g // L)
    # Same graph at a binary over-capacity input, without scanning through f.
    assert check_io(t, s, '1' + '0' * 64) == oracle(n, values, 1 << 64)
    if (t, s) == (2, 6):
        assert oracle(n, values, 0)[1:] == (5, 39)
    if (t, s) == (3, 3):
        good = [i for i, v in enumerate(values) if v > 1 and i.bit_count() == 5]
        labelled = [''.join(str((i >> ((-s*j) % n)) & 1) for j in range(n)) for i in good]
        assert sorted(labelled) == ['0101010101', '1010101010']
        orbits = {min(w[j:] + w[:j] for j in range(n)) for w in labelled}
        assert len(orbits) == 1 and len(labelled) == 2
        print(" period two:", sorted(labelled), "labelled=2, rotation quotient=1")


def main():
    for t, s in ((2, 6), (3, 3), (2, 1)):
        audit(t, s)
    print("PASS: 3 prescribed graphs, 9224 subsets, full polynomials for 13 thresholds,")
    print("      plus f=2^64 on the same graphs; reference, DP, binary I/O and witnesses agree.")


if __name__ == '__main__':
    main()
