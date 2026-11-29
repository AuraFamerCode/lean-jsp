import random, sys
import math

def max_chain(n, out):
    """max_chain of tournament given out[v] bitmask of vertices beaten by v."""
    memo = {0: 0}
    def f(S):
        if S in memo: return memo[S]
        best = 0
        T = S
        while T:
            v = (T & -T).bit_length() - 1
            T &= T - 1
            cand = 1 + f(S & out[v])
            if cand > best: best = cand
        memo[S] = best
        return best
    return f((1 << n) - 1)

def build(n, orient):
    out = [0]*n
    for (i,j), d in orient.items():
        if d: out[i] |= 1 << j
        else: out[j] |= 1 << i
    return out

def random_orient(n, rng):
    o = {}
    for i in range(n):
        for j in range(i+1, n):
            o[(i,j)] = rng.random() < 0.5
    return o

def search(n, target, attempts=200, steps=4000, seed=0):
    """try to find a tournament on n vertices whose max chain is <= target."""
    rng = random.Random(seed)
    bestoverall = None
    for a in range(attempts):
        orient = random_orient(n, rng)
        cur = max_chain(n, build(n, orient))
        for s in range(steps):
            keys = list(orient)
            k = rng.choice(keys)
            orient[k] = not orient[k]
            val = max_chain(n, build(n, orient))
            if val <= cur:
                cur = val
            else:
                orient[k] = not orient[k]
            if cur <= target:
                return orient, cur
            if bestoverall is None or cur < bestoverall[0]:
                bestoverall = (cur, dict(orient))
    return None, bestoverall

if __name__ == "__main__":
    n = int(sys.argv[1]); target = int(sys.argv[2])
    print(f"looking for n={n}, max chain <= {target}  (log2+1 = {int(math.floor(math.log2(n)))+1})")
    o, v = search(n, target)
    if o is None:
        print("not found; best achieved:", v)
    else:
        out = build(n, o)
        print("FOUND max chain =", max_chain(n, out))
        for i in range(n):
            print(f"  {i}: " + "".join("1" if out[i] >> j & 1 else "0" for j in range(n)))
        print("rows as ints:", [out[i] for i in range(n)])
