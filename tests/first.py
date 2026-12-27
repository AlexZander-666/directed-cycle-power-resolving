"""73. Fixed tests required by task.md. No external packages, no graph deletion."""
from collections import deque
from itertools import combinations


def bfs(n, s):
    """Read the arcs literally. No ceiling formula, no use of the window test."""
    table = []
    for w in range(n):
        dist = [None] * n
        dist[w] = 0
        queue = deque([w])
        while queue:
            a = queue.popleft()
            for step in range(1, s + 1):
                b = (a + step) % n
                if dist[b] is None:
                    dist[b] = dist[a] + 1
                    queue.append(b)
        assert None not in dist
        table.append(dist)
    return table


def failures(d, S, f, exact=False):
    """Return the first failed (F,u,v) or None, plus number of F visited."""
    n = len(d)
    tested = 0
    for r in ([f] if exact else range(min(f, len(S)) + 1)):
        if r > len(S):
            continue
        for F in combinations(sorted(S), r):
            tested += 1
            alive = S.difference(F)
            for u, v in combinations(range(n), 2):
                if not any(d[w][u] != d[w][v] for w in alive):
                    return (F, u, v), tested
    return None, tested


def forward_pair(n, u, v):
    """Shorter forward unit-step arc. For ties start at the larger label."""
    u, v = sorted((u, v))
    return (u, v) if 2 * (v - u) < n else (v, u)


def check_graph(t, s):
    n = t * s + 1
    d = bfs(n, s)
    V = range(n)
    assert all(d[w][u] == (((u - w) % n + s - 1) // s)
               for w in V for u in V)
    D = {(u, v): {w for w in V if d[w][u] != d[w][v]}
         for u in V for v in V if u != v}
    order = [(-j * s) % n for j in V]
    assert sorted(order) == list(V)
    W = {}
    for i in V:
        row = [(i - j * s) % n for j in range(t + 1)]
        assert len(set(row)) == t + 1 and row[-1] == (i + 1) % n
        assert set(row) == D[i, (i + 1) % n]
        start = (t * i) % n
        assert start not in W
        W[start] = row
        assert row == [order[(start + j) % n] for j in range(t + 1)]
    assert set(W) == set(V)
    for u, v in combinations(V, 2):
        a, b = forward_pair(n, u, v)
        q = (b - a) % n
        assert 0 < 2 * q <= n
        assert D[a, (a + 1) % n] <= D[u, v]
    print(f"t={t} s={s} n={n}: distances={n*n}, adjacent={n}, "
          f"starts={len(W)}, distinct_sets={len(set(map(frozenset, W.values())))}, "
          f"short_arc_pairs={n*(n-1)//2}, min_D={min(map(len,D.values()))}")
    return d, D, W


def counts(W, S):
    return [len(S.intersection(W[j])) for j in range(len(W))]


def main():
    d, D, W = check_graph(2, 6)
    assert W[0] == [0, 7, 1]
    print("R13: W[0]", W[0], "d(w,0),d(w,1)",
          [(d[w][0], d[w][1]) for w in W[0]])
    # M1: change only the eligibility of endpoints. All targets remain.
    S = {1, 3, 6, 8, 11}
    gold = failures(d, S, 0)
    original = min(counts(W, S)) >= 1
    no_ends = all(S.intersection(row[1:-1]) for row in W.values())
    no_last = all(S.intersection(row[:-1]) for row in W.values())
    assert gold == (None, 1) and original and not no_ends and not no_last
    assert S.intersection(D[0, 1]) == {1}
    print("M1: S", sorted(S), "f=0, BFS", gold, "window", original,
          "no endpoints", no_ends, "even missing last alone", no_last,
          "witness (0,1)", sorted(S.intersection(D[0, 1])))
    d, D, W = check_graph(3, 3)
    S = {0, 2, 4, 6, 8}
    assert forward_pair(10, 4, 9) == forward_pair(10, 9, 4) == (9, 4)
    assert W[7] == [9, 6, 3, 0] and set(W[7]) == D[9, 0] <= D[9, 4]
    assert counts(W, S) == [2] * 10
    gold = failures(d, S, 1)
    assert gold == (None, 6)
    print("C(10,3): (9,4) via (9,0), start=7, (w,d9,d0,d4)",
          [(w,d[w][9],d[w][0],d[w][4]) for w in W[7]],
          "S", sorted(S), "f=1, windows", counts(W, S), "BFS", gold)
    # M2: lower only the required source multiplicity. No change to f.
    S = S - {0}
    gold = failures(d, S, 1)
    c = counts(W, S)
    assert min(c) == 1 and gold[0] is not None
    assert S.intersection(D[9, 0]) == {6}
    assert all(d[w][9] == d[w][0] for w in S - {6})
    print("M2: S", sorted(S), "f=1, windows", c, "BFS first failure", gold,
          "true threshold", min(c) >= 2, "one source", min(c) >= 1,
          "explicit F=[6] pair=(9,0)")
    d, D, W = check_graph(2, 1)
    S = {0, 1}
    assert all(set(row) == {0, 1, 2} for row in W.values())
    assert failures(d, S, 1) == (None, 3)
    print("s=1: S", sorted(S), "f=1, windows", counts(W, S), "BFS", failures(d,S,1))
    # M3: quantify only over F of size exactly f.
    S = {0}
    gold = failures(d, S, 2)
    wrong = failures(d, S, 2, exact=True)
    assert gold == (((0,), 0, 1), 2) and wrong == (None, 0)
    assert min(counts(W,S)) < 3
    print("M3: S=[0] f=2, at most", gold, "exact", wrong,
          "true threshold", min(counts(W,S)) >= 3)
    print("PASS: all fixed examples and three single-condition controls.")


if __name__ == "__main__":
    main()
