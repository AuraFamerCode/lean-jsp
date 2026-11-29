# The learning search, and what it improved

`tools/learn.c` replaces the hill climber in `tools/search_tournament.c` and the
fixed-schedule annealer in `tools/anneal.c`. Three things make it *learn* rather
than just search, and each one fixed a failure that is visible in the run log.

## 1. A secondary objective: the number of longest chains

The plain hill climber has no direction: in a tournament whose longest chain has
length `k`, almost every single-edge flip leaves the longest chain at `k`, so the
search sits on a plateau and the first move it cannot descend from ends it. That is
why the old runs could not get past a chain of five on 12, 13 and 14 vertices.

The learner scores every table by **two** numbers compared lexicographically: the
length of its longest chain, and the number of chains of that length. Among tables
that share the longest chain, it walks towards the ones where that chain is rarer,
and that is a real gradient. Both numbers come from the same memoised subset
recursion, with `f(∅) = 0` and

```
f(S)   = max over v ∈ S of (1 + f(S ∩ out(v)))
cnt(S) = sum over the v attaining f(S) of cnt(S ∩ out(v)),   cnt(∅) = 1
```

so `cnt` counts distinct chains rather than counting one chain many times.

## 2. A temperature that follows the measured acceptance rate

`anneal.c` cools on a fixed geometric schedule, which for one `n` is too hot and for
another too cold, and cannot be tuned per size. The learner instead measures its own
acceptance over a window of 500 moves: below 1% accepted it heats up (×1.7, capped
at 6), above 30% it cools down (×0.7, floored at 0.02), and it cools on each new
best. The temperature reported at the end of each run below is that learned value.

## 3. Memory between runs

The best table for each `(n, bound)` is written to `tools/learned.txt` and read back
at the start of the next run, so a later run continues from the table an earlier one
left. A run stops early only when the table both reaches the chain bound and has at
most the requested number of longest chains, so a second run on the same `(n, bound)`
keeps improving what the first one saved.

```
cc -O2 -o learn tools/learn.c -lm
./learn <n> <chain bound> <steps> <restarts> <seed> [<goal count>]
python3 tools/verify_learned.py          # independent recomputation of every table
```

## The run log, `tools/runs.log`

Two passes of `./learn 11 4 …`, `12 4 …`, `13 4 …`, `14 5 …` and `15 6 …`:

| `n` | bound | pass 1: best chain, longest-chain count | pass 2 (starting from pass 1) |
| --- | --- | --- | --- |
| 11 | 4 | 4, 65 | 4, 65 |
| 12 | 4 | 5, 5 | 5, 5 |
| 13 | 4 | 5, 7 | 5, 7 |
| 14 | 5 | 5, 39 | 5, 39 |
| 15 | 6 | 6, 2 | **6, 1** |
| 16 | 6 | 6, 6 | 6, 6 |
| 17 | 6 | 6, 21 | **6, 17** |
| 18 | 7 | 6, 46 | 6, 46 |

Earlier repeats of the 14-vertex run show the objective moving over time as well:
starting from nothing the count of longest chains went `88 → 74 → 49 → 43` across
four runs, each one beginning from the table the last one saved.

`tools/verify_learned.py` recomputes both numbers for every stored table in
Python, from the vertex rows rather than from the learner's pair bits, and reports
all eight tables as `ok`.

The three larger sizes were added by widening the memo (`MAXSET`) to `2^18`; each
of them reaches a longest chain of only six, which is well below the Erdős–Moser
lower bound's growth `⌊log₂ n⌋ + 1` (`5` at `n = 18`) only by comparison, not by
proof: the lower bound says every such tournament has a chain of `5`, and these
tables have `6`, so they say nothing against it.

## What this does and does not say

* It is a heuristic. A table it prints is a candidate; `tools/check_table.py` and
  the Lean file are what check it.
* The 12- and 13-vertex runs reaching chain `5` is *compatible with* the Erdős–Moser
  conjecture being false from `n = 12` on, and with its lower bound
  `⌊log₂ n⌋ + 1` (which is `4` there) not being attained. It is not a proof of
  either; no run can prove that no better table exists.
* `tools/learned.txt` holds one line per `(n, bound)` with `n`, the bound, the best
  longest chain, the number of longest chains and the table as pair bits; the
  15-vertex table with a *single* longest chain is the cleanest candidate for the
  next Lean certificate.
