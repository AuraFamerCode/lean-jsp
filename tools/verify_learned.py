#!/usr/bin/env python3
"""Independent check of every table in tools/learned.txt.

The learner in `learn.c` scores a tournament by two numbers, the length of its
longest chain and the number of chains of that length, both computed by a subset
recursion over the orientation it stores. This script reads the stored tables back
and recomputes both numbers by a *different* recursion (over the vertices, in
Python, from the vertex rows rather than from the pair bits), so a mistake in the
learner's recursion or in its file format shows up here.

    python3 tools/verify_learned.py [tools/learned.txt]
"""
import re, sys

path = sys.argv[1] if len(sys.argv) > 1 else "tools/learned.txt"


def rows_of(n, bits):
    rows = [0] * n
    k = 0
    for i in range(n):
        for j in range(i + 1, n):
            if bits[k]:
                rows[i] |= 1 << j
            else:
                rows[j] |= 1 << i
            k += 1
    assert k == len(bits), (n, len(bits))
    return rows


def check(n, rows):
    for i in range(n):
        assert not (rows[i] >> i) & 1, "self-loop"
        for j in range(i + 1, n):
            assert ((rows[i] >> j) & 1) ^ ((rows[j] >> i) & 1) == 1, (i, j)
    # longest chain and the number of longest chains, over all vertex subsets
    length = [0] * (1 << n)
    count = [0] * (1 << n)
    count[0] = 1
    for S in range(1, 1 << n):
        best = 0
        ways = 0
        for v in range(n):
            if (S >> v) & 1:
                sub = S & rows[v]
                c = 1 + length[sub]
                if c > best:
                    best, ways = c, count[sub]
                elif c == best:
                    ways += count[sub]
        length[S], count[S] = best, ways
    return length[-1], count[-1]


ok = 0
for line in open(path):
    m = re.match(r"n=(\d+) bound=(\d+) best=(\d+) count=(\d+) rows=(.*)", line.strip())
    if not m:
        continue
    n, bound = int(m[1]), int(m[2])
    claimed_best, claimed_count = int(m[3]), int(m[4])
    bits = [int(x) for x in m[5].split()]
    got_best, got_count = check(n, rows_of(n, bits))
    agree = (got_best, got_count) == (claimed_best, claimed_count)
    ok += agree
    print(f"n={n:2d} bound<={bound} claimed=({claimed_best},{claimed_count}) "
          f"recomputed=({got_best},{got_count}) {'ok' if agree else 'MISMATCH'}")
print(f"{ok} table(s) verified")
sys.exit(0 if ok else 1)
