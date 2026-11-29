"""Independent checks of the bit-mask tables used in Jsp001021.lean.

Nothing here shares code with the Lean file. For every table it checks
  * no loops, and every pair oriented exactly one way;
  * the largest transitive subtournament (a chain: every earlier vertex beats
    every later one), computed exactly.

It also reports how the eleven-vertex table behaves under single-edge flips, which
is how its rigidity was measured while searching.

Run:  python3 tools/check_table.py
"""

import itertools

TABLES = {
    "t1": ([0], 1),
    "t2": ([2, 0], 2),
    "t3": ([2, 4, 1], 2),
    "t7": ([42, 112, 67, 22, 37, 76, 25], 3),
    "t11": ([666, 220, 1193, 1872, 420, 331, 533, 1640, 1223, 1334, 115], 4),
}


def beats(rows, i, j):
    return (rows[i] >> j) & 1 == 1


def is_tournament(rows):
    n = len(rows)
    if any(beats(rows, i, i) for i in range(n)):
        return False
    return all(beats(rows, i, j) != beats(rows, j, i)
               for i in range(n) for j in range(n) if i != j)


def max_chain(rows):
    """Exact maximum over all subsets, by dynamic programming on bit masks."""
    n = len(rows)
    out = [rows[i] & ((1 << n) - 1) for i in range(n)]
    memo = {0: 0}

    def best(mask):
        if mask in memo:
            return memo[mask]
        result, rest = 0, mask
        while rest:
            v = (rest & -rest).bit_length() - 1
            rest &= rest - 1
            result = max(result, 1 + best(mask & out[v]))
        memo[mask] = result
        return result

    return best((1 << n) - 1)


def brute_force_max_chain(rows):
    """Same value by enumerating subsets and orderings, for small tables."""
    n = len(rows)
    top = 0
    for k in range(1, min(n, 6) + 1):
        for perm in itertools.permutations(range(n), k):
            if all(beats(rows, perm[a], perm[b])
                   for a in range(k) for b in range(a + 1, k)):
                top = max(top, k)
    return top


def main():
    for name, (rows, expected) in TABLES.items():
        assert is_tournament(rows), f"{name}: not a tournament"
        value = max_chain(rows)
        small = brute_force_max_chain(rows) if len(rows) <= 9 else value
        assert value == small, f"{name}: DP and brute force disagree"
        assert value == expected, f"{name}: max chain {value} != {expected}"
        print(f"{name}: {len(rows):2d} vertices, valid tournament, "
              f"max chain {value}, bound floor(log2 n) + 1 = {expected}")

    rows, expected = TABLES["t11"]
    n = len(rows)
    flips = [(i, j) for i in range(n) for j in range(i + 1, n)]
    survived = 0
    for (i, j) in flips:
        flipped = list(rows)
        for index in (i, j):
            flipped[index] ^= 1 << (j if index == i else i)
        if not is_tournament(flipped):
            continue
        if max_chain(flipped) <= expected:
            survived += 1
    print(f"t11: of {len(flips)} single-edge flips, only {survived} keep it a "
          f"tournament with max chain <= {expected}")


if __name__ == "__main__":
    main()
