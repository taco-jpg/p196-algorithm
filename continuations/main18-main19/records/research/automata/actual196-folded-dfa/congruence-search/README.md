# Shared prefix runs and a 50-state lower bound for decimal 196

**Decimal 196 remains undecided.** The combined arithmetic case replay
rules out every DFA with 49 states or fewer for the original Boolean
certificate. The repository's Lean theorem still gives the formal bound
of [46 states](../../../../lean/P196/Automata/Actual196/FoldedDFA/FortySixStateLowerBound/All.lean).
The new computational proof uses that project's earlier separated-prefix
arguments, literal decimal arithmetic and exhaustive branch replay.

## Closing the nine remaining 49-state branches

The [previous checkpoint](../sixth-state/README.md) left nine histories
at budget 49. A history fixes a basis of 49 pairwise distinct prefix
states and possibly some other equalities. Every auxiliary prefix must
then match one of the 49 known states. To eliminate a match, the replay
checks a sequence of literal decimal additions and replacements before
a shared suffix. Each replacement uses an equality from the branch.
The starting word is forced by closure from 196. The last admissible
word has a palindromic next sum, which would contradict safety.

The first new pass searches all nine histories from actual times
0 through 190. It ranks candidates consisting of observed prefixes
of length through six and single-letter extensions of the known
representatives. Candidates must have at most seven unexcluded
destinations among the common representatives after 320 queue items
and depth 42 per pair. This adds one prefix to the earlier pool.
The resulting [eight closed cases](branches.json) use 87 internal
nodes, 147 joint contradictions and 145 additional direct traces.
The weighted queue experiment, which prioritizes shorter folds and
proximity to the immediate forbidden patterns, added nine prefixes
under the same screening rule. It closed no case. The exact replay
of that attempt is in [weighted.json](weighted.json).

The final branch is `m_la/ijjpee|/qsob|||`. It retains the equality
of the states reached by `sh` and `qsob`. The [final pass](final-branch.json)
uses the existing 33 additional prefixes, 5,500 queue items for
tentative cuts and branching depth nine. Its 14 internal nodes and
23 joint contradictions close the last history. There are 141 additional
direct traces. All three passes use prefix replacement on
words encoding decimal pair sums. They recheck admissibility at each
arithmetic step and use exact decimal palindrome tests.

The union of the earlier checked cases and these newly covered cases
exhausts budget 49. [advance.py](advance.py) then enumerates every fresh
alternative at budget 50. It verifies matching branch labels, exact
coverage of each new tree and every arithmetic trace. It enumerates
4,048 histories, with individual histories retained even when they
have equivalent sets of named states. The [first 40](first50.json)
closed with 58 internal nodes, 157 joint contradictions and 317
additional direct traces.

The [next 360 cases](next50.json) closed 356 histories, with 643
internal nodes, 1,642 joint contradictions and 1,116 additional direct
traces. Four histories in that batch and 3,648 untested histories
remain at 50 states.

This is a computational argument for a necessary bound. The new
cases have no new Lean endpoint. Existence at 50 states or any larger
size remains open.

## Exact shared prefix assignments

[search.py](search.py) names states by representative prefixes.
Unlike the earlier prefix-closed construction, some proper prefixes
can have no assigned state in the list. The solver routes every
relevant prefix in a shared trie through a single transition table,
with a one-hot choice for its destination. The empty prefix starts at
state zero. For each newly observed word, the membership variable
is equated to the terminal bit with the corresponding center in
whichever state the trie selects. Arithmetic implications remain
active after arbitrary changes of the table.

The initial formula includes the literal seed `hK`, the recorded
number of actual terms, the fixed representative assignments, sound
one-step safety constraints and up to 84 literal implication paths
selected from the existing history. Route constraints include a
branch's required equalities. A single-pair trace can also rule out
a destination for a named state's transition. Each search stops at
its specified model count or the per-query solver limit. The
50-state trial additionally propagates the exact archived two-step
safety filter over valid-prefix product states. The last 49-state
branch includes [3,850 conditional separations](trial-hard/separations.json)
derived under its required equality by [separations.py](separations.py).

| Trial | State count | Initial seed | Query limit | New tables checked | Stop |
|---|---:|---:|---:|---:|---:|
| 49 | 49 | 22701 | 45 s | 16 | Round limit |
| 50 | 50 | 22801 | 60 s | 11 | Solver unknown at query 11 |
| 51 | 51 | 22901 | 45 s | 16 | Round limit |
| hard | 49 | 23001 | 75 s | 8 | Round limit |

Query numbers are zero based. Solver seeds are the initial seed plus
the query number. The first 15 model records from trial 49 were
available to the last 49-state search at launch. Both runs tested
distinct tables. All archival model files and raw native witnesses
are restored by [models.py](models.py). For the four shared-trie
trials, replay verifies each saved propositional assignment against
the corresponding formula. The timeout record binds the precise
DIMACS position.

## Refining a three-step safety filter

[deep_cover.py](deep_cover.py) starts with the 523-state three-step
filter in the round-two archive. It selects arithmetic separation
cliques inside thirteen fibers. A clique assigns fixed slot names
to mutually incompatible prefixes reaching the same base state.
Each trial adds either one or two extra slots to every fiber visited
by an actual iterate in the first 126 terms. Transitions stay within
the projected destination fiber. The first eight models could not
learn a cut that trims trailing pairs whenever that trim changes the
projected prefix states. They still rejected distinct tables by their
exact product paths. The follow-up uses untrimmed equality constraints
and includes all those paths. Every new witness in that run contributed
to the subsequent queries. Candidate generation is restricted to
these finite families. None is exhausted.

| Trial | Allocated slots | Reachable states observed | Initial seed | Query limit | New tables checked |
|---|---:|---:|---:|---:|---:|
| deep | 563 | 556 | 23101 | 45 s | 8 |
| deep-full | 572 | 556 to 564 | 23201 | 45 s | 12 |

Every one of the 71 new tables was checked by the whole synchronized
carry product for the real seed, full safety and all successor edges.
All products finished within the 1,500,000-node cap. The largest had
88,882 nodes. The independent arithmetic replay verified the 1,136
stored path records. The native checker uses starting cells from the
literal orbit through time 125 when selecting short witnesses.
Closure itself ranges over all admissible inputs. Repeated paths
can occur across the two scoring objectives. See [summary.json](summary.json)
for the exact counts by path length and state count.

## Reproduction and continuation

Use Linux, Bash, Python 3.12 with NumPy, xz support and a C++20 compiler.
The optional synthesis continuation uses CaDiCaL 2.1.3.

```bash
bash run.sh quick
bash run.sh native
bash run.sh discover
bash run.sh resume
```

The quick replay checks the earlier case evidence, new branch trees,
all stored model reports, arithmetic paths, table identities,
assignments for the shared-prefix searches and exact DIMACS hashes.
The native mode also regenerates the domains and product reports.
The discovery mode rediscovers the nine case results and the
conditional separation records. Earlier inputs are obtained from the
repository and bound by the checkpoint manifest. The manifest now
lists tracked research files only. Six stale Python bytecode entries
were dropped because they were absent from a fresh checkout.

The continuation reconstructs the full-prefix three-step refinement
with all twelve failed tables and starts with seed 23213. Its next
formula has 137,297 variables and 1,333,384 clauses at SHA-256
`ac703a2fdfc9fa0effbf43159f8fd995a2341db0ef4b38624fae2347729faa9a`.
The interrupted 50-state query has 208,170 variables and 2,599,478
clauses at SHA-256
`7412436ade021c76d6bcfdcf11a484ed8d141c270174f0acaff66bbd1cf22b2a`.
Restart it from the restored artifacts with a larger query budget or
a new solver seed. The remaining fresh cases at budget 50 are
independent of these synthesis searches. Use the deterministic case
order and `--offset` and `--count` to extend the case evidence.

The target is still concrete Boolean data passing
`Agent104.DFASafety.checkBooleanCertificate196` and its soundness
application in pinned Lean and under the repository verifier.
No exact completion was found in this checkpoint.
