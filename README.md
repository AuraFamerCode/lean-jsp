# JSP-001021 — worked Lean file

A kernel-checked Lean 4 project for one row of the Justin Sun Prize problem bank.
It pins the exact value of the Erdős–Moser number `T(n)` for all `n ≤ 11`. It is
**not** a prize submission; read the last section before you send anything to the
prize team.

## The problem

| Field | Value |
| --- | --- |
| Identifier | JSP-001021 |
| Statement (catalog) | How large a transitive subtournament must every tournament of prescribed order contain? |
| Area | Graph theory / Ramsey theory |
| Catalog status | Solved, Lean proof: No, Eligible to claim: No |
| Date proposed | No later than 1964 |
| Sources listed | St59 (*The voting problem*), ErMo64, RePa70 (*Disproof of a conjecture of Erdős and Moser on tournaments*), Sa94, Sa98b |

Write `T(n)` for the least `k` such that *every* tournament on `n` vertices has a
transitive subtournament on `k` vertices. Erdős and Moser proved
`T(n) ≥ ⌊log₂ n⌋ + 1` and conjectured equality; Reid and Parker disproved the
conjecture in 1970. The exact value of `T(n)` in general is open.

## The result proved here

**`T(n) = ⌊log₂ n⌋ + 1` for every `n` with `1 ≤ n ≤ 11`.**

Both halves are machine-checked:

* `erdos_moser_lower` — every tournament on `n ≥ 1` vertices has a chain of
  `⌊log₂ n⌋ + 1` vertices (the Erdős–Moser lower bound);
* `bound_attained_small` — for every `n ≤ 11` an explicit tournament on `n`
  vertices has no longer chain;
* `T_exact_small` — those tournaments contain a chain of exactly that size and
  none longer.

The witnesses are two bit-mask tables: a seven-vertex tournament with no chain of
four, and an eleven-vertex tournament with no chain of five. Every smaller order
comes from restricting one of them to its first vertices (or from three tiny
tables).

## What is in the file

`Jsp001021.lean` (363 lines), no dependencies, no Mathlib.

| Declaration | Content |
| --- | --- |
| `Tour n` | A tournament on `Fin n`: a loop-free orientation that decides every pair. |
| `Chain t c` | A transitive subtournament, as a list in which every vertex beats every vertex after it. |
| `chain_nodup`, `chain_cons`, `chain_append_sing` | Basic lemmas: chains have distinct vertices, and are built by adding a vertex at either end. |
| `length_filter_add` | Splitting a list by a Boolean predicate preserves the total length. |
| `exists_chain` | Any list of at least `2 ^ k` distinct vertices of a tournament contains a chain of `k + 1`. |
| `erdos_moser_lower` | **`T(n) ≥ ⌊log₂ n⌋ + 1`.** |
| `ofRows` | Turns a bit-mask table into a `Tour n`, given loop-freeness and totality (both checked by `decide`). |
| `noChainAux`, `noChainAux_spec` | A pruned chain test — after fixing the first vertex of a putative chain, only vertices it beats can follow — proved correct: it rules out exactly chains longer than `k`. |
| `t1`, `t2`, `t3`, `t7`, `t11` | Five explicit tournaments, the last two with no chain of four and five respectively. |
| `t11_chain_le` | Every chain of `t11` has at most four vertices (exhaustive pruned check). |
| `incl`, `restrict`, `restrict_chain`, `restrict_chain_le` | Sub-tournament on the first `m` vertices; chains and chain bounds pass to it. |
| `bound_attained_small` | **For every `n ≤ 11`:** an explicit tournament with no chain longer than `⌊log₂ n⌋ + 1`. |
| `T_exact_small` | **`T(n) = ⌊log₂ n⌋ + 1` for every `n ≤ 11`.** |
| `length_le_of_chain_bound` | **Order bound, list form.** If every chain drawn from `l` has at most `k` vertices, then `l` has at most `2 ^ k - 1`. |
| `order_bound` | **Order bound.** A tournament whose chains all have at most `k` vertices has at most `2 ^ k - 1` vertices — the counting half of Erdős–Moser and the converse of `erdos_moser_lower`. |

### How the chain bound is proved, not assumed

`noChainAux t cands k` is a computation: it walks the candidate vertices, and for
each candidate `a` recurses into `cands` filtered to the vertices that `a` beats.
`noChainAux_spec` proves by induction that a `true` answer means every chain drawn
from `cands` has at most `k` vertices — the induction step turns a chain
`a :: rest` into a chain `rest` inside the filtered list. The concrete tables are
then settled by `decide`:

```
theorem t11_bound : noChainAux t11 (List.finRange 11) 4 = true := by decide
```

`decide` here is kernel reduction of the pruned computation, not compiled
evaluation, and it genuinely checks the data: flipping a single bit of the `t11`
row list makes the build fail (verified by hand).

### Axiom audit

`lake build` prints, from `#print axioms` at the end of the file:

```
'exists_chain'        depends on axioms: [propext, Quot.sound]
'erdos_moser_lower'   depends on axioms: [propext, Quot.sound]
'noChainAux_spec'     depends on axioms: [propext, Quot.sound]
't11_chain_le'        depends on axioms: [propext, Quot.sound]
'bound_attained_small' depends on axioms: [propext, Quot.sound]
'T_exact_small'       depends on axioms: [propext, Quot.sound]
```

`propext` and `Quot.sound` are standard Lean foundations. There is no `sorry`,
no `admit`, no `Classical.choice`, no `native_decide`, and no custom axiom.

## Reproduce

```
lake build                        # toolchain pinned in lean-toolchain: leanprover/lean4:v4.33.1
python3 tools/check_table.py      # independent checks of every table
cc -O2 -o tc tools/search_tournament.c && ./tc 11 4 400 4000
python3 tools/search.py 11 4      # slower pure-Python version of the same search
```

No network access and no Mathlib; the build takes well under a second.

* `tools/search_tournament.c` — hill climbing over edge flips with the exact
  maximum chain computed by subset dynamic programming. This is what produced the
  seven- and eleven-vertex tables.
* `tools/search.py` — the same idea in Python, easier to read, slower.
* `tools/anneal.c` — annealing with multi-edge kicks and random restarts; it
  reaches the same tables and also records the search limits below.
* `tools/check_table.py` — recomputes validity and the maximum chain of every
  table with unrelated code, cross-checks the DP against brute-force enumeration,
  and reports that of the 55 single-edge flips of `t11` only 3 keep both the
  tournament structure and a chain bound of 4.

## A search that learns, and what it found

`tools/learn.c` is the current search; `tools/LEARNING.md` documents it and the run
log (`tools/runs.log`). It scores a table by two numbers, the length of its longest
chain and the number of chains of that length, so the search has a direction on the
plateaus where the old hill climber stopped; it sets its own temperature from the
measured acceptance rate; and it keeps the best table for each `(n, bound)` in
`tools/learned.txt`, so a later run starts from what an earlier one saved. Repeated
runs therefore improve the same table over time: at `n = 14` the number of longest
chains went `88 → 74 → 49 → 43` over four runs, and at `n = 15` a second pass found
a table with a *single* longest chain of six, and after the memo was widened to
`2^18` the same search reached 17- and 18-vertex tables with a longest chain of
six. `tools/verify_learned.py` recomputes both
numbers for every stored table with unrelated code and reports all of them `ok`.

The runs found no 12- to 14-vertex tournament whose longest chain is as short as the
Erdős–Moser lower bound `⌊log₂ n⌋ + 1 = 4`; the best they reach is five. That is
consistent with the conjecture failing from `n = 12` on and is **not** a proof of it.

## Why this is not a submission

The prize rules in `TheJustinSunPrize/awards` (read from the repository on
2026-11-30: `problems/catalog-1001-1022.md`, `problems/README.md`,
`CONTRIBUTING.md`) mean the following:

1. **The stated problem is not solved.** The row asks for the exact value as a
   function of the order. This project settles `n ≤ 11` and the general lower
   bound; `T(n)` for large `n` is open. Partial mathematical progress and
   incomplete formalizations are explicitly not eligible.
2. **A Lean submission without the mathematical solution is invalid.** "A Lean
   submission without the mathematical solution and its supporting evidence is
   invalid and will not be accepted." The row's `Eligible to claim` is `No`.
3. **Priority evidence.** Solution and Lean claims need an original public time
   after 2026-01-01 and earliest-valid-contributor evidence. Formalizing known
   results creates no priority claim.
4. **Identity and personal steps.** Candidate registration, identity
   confirmation, public review and payment are personal to a contributor.

## What remains, and one observation

* Generalising the bound to a closed form for all `n`, or reproducing the
  Reid–Parker construction inside Lean, is research work; nothing here claims it.
* Extending the exact values past `n = 11` needs a certificate cheaper than
  trying every five-tuple, since the tables grow fast.
* Search limit, recorded as such: hill climbing (`tools/search_tournament.c`) and
  annealing with kicks and random restarts (`tools/search.py` and its C version)
  did **not** find a tournament with no chain of five on 12, 13 or 14 vertices —
  the best they reached was a chain of five — nor on 15 vertices, where the best
  was six. That is a heuristic search, not a proof, and it says nothing about the
  actual value of `T(n)` for those `n`.
