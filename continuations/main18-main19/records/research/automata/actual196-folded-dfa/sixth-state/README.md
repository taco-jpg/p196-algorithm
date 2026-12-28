# A larger state bound and new transition searches for decimal 196

**Undecided.** None of the 490 new transition tables admits an accepting
mask satisfying the actual seed, safety and successor closure. This report
separates three different statements.

| Scope | Necessary number of states | Evidence |
|---|---:|---|
| Any passing Boolean DFA for decimal 196 | 46 | [Lean theorem](../../../../lean/P196/Automata/Actual196/FoldedDFA/FortySixStateLowerBound/All.lean), including the semantic version |
| Any such DFA, extending the same case proof by integer computation | 49 | [Case verifier](frontier.py) and explicit arithmetic traces |
| Refinements of the particular [45-state transition table](../shortest-terminal-paths/models/k45p72/000.json) | 152 | Prefix inequalities, state naming, SAT reduction and checked LRAT proofs |

The second and third rows involve mathematical reductions outside Lean.
No lower bound gives existence at its endpoint. The target remains
`Agent104.DFASafety.checkBooleanCertificate196 B raw rb = true` and the
soundness application to the original conjecture in
[Actual196Certificate.lean](../../../../lean/P196/Automata/Actual196/FoldedDFA/Actual196Certificate.lean).

## Why an extra state is forced

Write a prefix as a sequence of letters from a through s for opposite digit
sums 0 through 18, read outside in. A final A denotes no center. B through K
denote center digits 0 through 9. The actual start is hK. If prefixes p
and q reach the same DFA state, replacing p by q before any common suffix
preserves acceptance. A contradiction trace begins at an actual input that
closure forces from 196. It may swap equal prefixes and take exact forward
steps. It ends at an input whose next sum is a palindrome, contradicting
safety. Only forward steps and the final test require admissibility.
A swap uses the total DFA and retains the same suffix.

The [previous proof](../fifth-state/README.md) gives six choices of a
separated list of 44 prefixes. Its fourteen rows cover every case where
the auxiliary prefixes all return to their corresponding list. The
new lemma [old_options](../../../../lean/P196/Automata/Actual196/FoldedDFA/FortySixStateLowerBound/Core.lean)
lets the proof use those same exclusions under a different state budget.
If no auxiliary prefix is fresh, the previous contradictions still apply.
If some prefix is fresh, append it. Under a 45-state budget the resulting
list represents every state.

For each of the fourteen possible extensions, [rows.json](rows.json)
supplies direct exclusions, encoded as an orbit time followed by F
(forward), L (row prefix to column prefix) or R (reverse replacement).
There are 1,017 checked entries in twenty rows. [trees.json](trees.json)
branches on the surviving state choices. All 57 leaves have joint
substitution traces, totaling 1,211 moves. Lean checks the excluded
destinations, the exhaustive disjunctions and the terminal contradictions.
The theorem `Fusion196.FortySix.passing_requires_46` extracts precisely
the literal Boolean checker's hypotheses. [generate.py](generate.py)
rebuilds the generated modules from the records and the earlier proof.

### Iterating the argument

The same step works at every internal node. Suppose its current list
contains b separated prefixes. For a queried prefix p there are just two
possibilities. It matches a listed prefix, in which case a direct
exclusion or a recorded child applies. Or it is distinct from the whole
list, in which case append p and retain exactly the equalities on the
path to this node. Every internal node requires its own fresh case when
the budget increases by one. The path key separates successive extensions
with a vertical bar. No independence between case choices is assumed.

| List size | Extensions checked | Internal nodes | Joint contradictions | Extra direct traces | Open |
|---:|---:|---:|---:|---:|---:|
| 45 | 14 | 77 | 57 | 0 | 0 |
| 46 | 77 | 247 | 296 | 302 | 0 |
| 47 | 247 | 628 | 942 | 626 | 0 |
| 48 | 628 | 1,561 | 2,838 | 849 | 0 |
| 49 | 1,561 | 3,908 | 8,245 | 1,899 | 17 |

[frontier.py](frontier.py) reads the original 41 anchors from the Lean
source, checks the six lists and earlier arithmetic cases, and enumerates
all fresh extensions. For each it tests coverage of every destination,
replays literal decimal additions, checks each swap against the current
equalities and verifies the final palindrome. A null subtree records
an open branch. The auxiliary levels use [next-state.json](next-state.json),
[further.json](further.json), [third.json](third.json) and [fourth.json](fourth.json).
This argument relies on the previously proved 44-prefix alternatives.
The extra levels have no Lean endpoint in this checkpoint.

Of the 17 open branches in the last row, [two further passes](revisit.json)
close eight, leaving nine branch histories. [Their replay](revisit.py)
checks every additional direct and joint trace. The first pass increases
the tentative search to 2,400 queue items and branching depth five.
The second uses actual inputs through time 190, adds the [33 candidate
prefixes](extra.json) to the pool and uses 1,250 items and branching depth
three. An open history signifies that a sufficient contradiction has
not yet been found. Different histories can lead to the same set of
representatives. The 49-state question remains open.

[discover.py](discover.py) and [reach.cpp](reach.cpp) search for these
proofs. The deterministic pool has 174 candidate prefixes. The search
starts with replacements in actual words at times 0 through 95 and limits
words to 56 symbols. Direct searches inspect at most 10,000 queue items
through depth 80. Joint searches inspect 10,000 through depth 70, or
1,250 through depth 60 for tentative branches (1,150 at the extra
levels). Up to six remaining destinations are considered per prefix,
with branching depth five initially and three at the extra levels.
A missing trace never justifies an exclusion. The separate checker
only needs a sufficient set of successful traces.

## Independent edge choices and guarded induction

The first new transition family fixes distinct states for the prefix
closure of the m, la basis plus l and fc, giving 58 representatives.
The table has 19 outgoing edges per state. For an edge from the state
named p on x, remove a possible destination named q when equality of px
and q forces a contradiction. The domain search uses 480 queue items
and depth 45. These choices need no projection onto any of the previous
24 transition tables. Distinctness of all tree nodes is a construction
choice.

[guards.py](guards.py) uses one-hot transitions and an explicit safety
monitor. For a word seen on a failed path it creates a Boolean membership
variable. Under the guard that the edges reading all but the last pair
are unchanged, the variable must equal the terminal bit at whichever
state the last edge selects. For a word with no pairs it binds the
initial state directly. This leaves the last edge free. The solver keeps
the forced actual input, each implication from a path input to its
successor and rejection of the last input. The guard makes these
constraints valid when other edges change. All four searches start at
the real seed. The bounded constraints propose tables. Full acceptance
completion is tested separately for each table.

| Family | States | New tables | Paths | Next seed |
|---|---:|---:|---:|---:|
| [Independent edges](trie-58/config.json) | 58 | 48 | 768 | 21151 |
| [Preserve the immediate safety class](trie-typed/config.json) | 58 | 96 | 1,536 | 21403 |
| [Project onto the two-step filter](trie-two/config.json) | 89 | 128 | 2,048 | 21637 |
| [Preserve both classes](trie-pair/config.json) | 92 | 144 | 2,304 | 21847 |

The two-step filter is the exact archived round-two transition table and
mask. The last two families grow the representative list whenever an
edge has no surviving destination in the required class. The final
family also keeps the immediate safety class separate. The C++ checker
builds the complete product for all four. All recorded paths in the
first family have zero intervening successor edges. The next two
families have one, and the last has two. This describes the recorded
paths only.

For example, the first 92-state table puts hK and fgeK in cell (8,10).
The decimal integer 5649000 realizes fgeK and produces 5658465, folded
as kmjJ. That input shares cell (50,9) with ljJ, realized by 99802.
Its sum 120701 folds to cchA, sharing cell (7,0) with gA. Finally 60
realizes gA and yields 66. The chain forces acceptance of an unsafe
input under those transitions. The substitutions are hypothetical
equal-cell replacements, so 66 is not asserted to lie on the 196 orbit.

Each family includes domains, a configuration, a step log and a
lossless compressed stream of model files and product reports.
[archive.py](archive.py) restores them. Replay checks every stored SAT
assignment against every clause, regenerates each next DIMACS hash and
independently verifies the arithmetic. CaDiCaL 2.1.3 received a 30-second
limit per query with the initial seed in the configuration plus the
zero-based round index. All four stopped at their round limits.

### Search at the new computational minimum

A separate [49-state run](sparse-49/config.json) uses the unresolved
branch `m_la/hohcd||||`. Its 49 representatives need not be prefix
closed. The solver introduces a one-hot state for every missing proper
prefix and imposes the shared transition constraints needed to route
all 49 representatives correctly. It also uses the direct domain test,
the safety monitor, the actual seed and the guarded implication learner.
All 32 models (seeds 22601 through 22632, 25 seconds per query)
were checked against the full product. They yielded 512 path records,
each involving a direct collision. No branch exclusion follows from
testing this finite selection.

## New capacity bounds for refinements

For a fixed reachable base table, a refinement has a map onto its
states preserving the start and all 19 transitions. A family of pairwise
incompatible prefixes in the same base state requires at least that
many distinct states above it. Summing these requirements over fibers
is sound since a refinement state has exactly one projection. Every
reachable base state requires at least one preimage.

[capacities.py](capacities.py) considers the 744 distinct prefixes
through length 12 of actual inputs at times 0 through 95. Inside each
fiber it draws edges with a direct contradiction (600 queue items,
depth 50). The selected cliques alone suffice. The arithmetic audit of
[capacities.json](capacities.json) checks 2,803 distinct pair witnesses
and all projections. The resulting minima across the 24 base tables
range from 109 to 157.

[extend.py](extend.py) goes beyond the observed prefixes. Start a
singleton when no nontrivial clique was selected. Extend each named
prefix by each letter. If the resulting prefix is incompatible with
every current member of its destination clique, add it to that clique
and process its extensions too. This uses 480 queue items and depth 45,
with an assertion that the work list never exceeds 500. All 24 runs
exhausted the list. The [expanded data](extended.json) checks 712
additional pair witnesses and gives lower bounds ranging from 119 to
175. In particular, the bound for `k45p72/000` increases from 126 to 144.

For this base the initial clique consists only of the empty prefix.
Every other clique can name the first slots of its fiber by an
independent permutation, exactly as in the [anchoring argument](../anchored-covers/README.md).
If an additional prefix cannot coincide with a named prefix, prohibit
the corresponding slot. This adds 2,839 independently replayed prefix
exclusions. [expanded_budget.py](expanded_budget.py) includes those
unit clauses and uses the existing exact total-budget encoding with
all inherited forbidden paths. Unused or unreachable slots need not
be charged to a passing automaton. Any passing refinement within
budget can be renamed and represented in the formula.

All the following searches project to `k45p72/000`. They ran in the
listed order. The last two inherit the 153-state paths. The first
resumes the previous anchored run. The later ones include all four
new tree families in their history.

| Budget | Initial seed | Query cap | New tables | Result | Lean LRAT actions |
|---:|---:|---:|---:|---|---:|
| 73 | 20205 | 60 s | 6 | UNSAT after 6 models | 100,991 |
| 126 | 21901 | 45 s | 16 | Round limit | |
| 144 | 22011 | 45 s | 0 | UNSAT | 4,949 |
| 148 | 22101 | 45 s | 0 | UNSAT | 24,933 |
| 153 | 22201 | 45 s | 12 | Round limit | |
| 151 | 22301 | 45 s | 0 | UNSAT | 88,277 |
| 152 | 22401 | 45 s | 8 | Round limit | |

The 153-state process was interrupted by memory pressure after eleven
models. The twelfth query resumed from the already written DIMACS with
seed 22212. Normal replay regenerates its exact input and checks its table
and arithmetic report. Every UNSAT formula was regenerated, checked
against its digest and tested by both the independent RUP checker and
the pinned Lean LRAT program. The proof files were generated by running
`cadical -q --plain --lrat --no-binary --seed=N input.cnf proof.lrat`
with the final query seed N. The result at 151 excludes every passing
refinement of this base through 151 states. The SAT reductions and
their correspondence to the arithmetic conditions are external to the
Lean theorem. The 152- and 153-state runs reject individual models
only. Neither budget is exhausted.

## Full checks and limits

[summary.json](summary.json) covers 490 distinct reachable transition
tables after breadth-first canonical renaming. The search checks against
the earlier saved table history before submitting candidates. Each
report comes from the [exact product](../shortest-terminal-paths/quotient.cpp)
with arguments `1500000 125`. It computes all safety cells and all
successor arcs using the folded transducer, including both overflow
branches. Every product finished, with at most 384,926 product nodes.
A path begins at a forced cell and ends at a forbidden cell. No accepting
mask works if such a path exists. The 125 bound selects additional path
sources from the literal orbit. It does not bound successor closure.

The arithmetic replay checks each equal cell, each forward step and
the final palindrome using decimal integers. Of the 7,840 path records,
1,929 have zero intervening successor edges, 3,607 have one and 2,304
have two. The two cost functions can record the same path. There is no
claim of 7,840 unique paths. No candidate reached the final Boolean
certificate stage, and no palindrome was obtained on the actual orbit.

## Reproduction and continuation

Use Linux, Python 3.12 with NumPy and assertions enabled, Bash, xz,
GCC 14.2 with C++20, CaDiCaL 2.1.3 for synthesis and the pinned Lean
4.19.0. Run from this directory. The full replay needs several GB of
free memory. Run the Lean build separately on memory-constrained hosts.

```bash
bash run.sh quick
bash run.sh full
```

The first checks the recorded arithmetic, case coverage, regenerated
Lean sources, saved assignments, formula hashes and RUP evidence. The
second also rediscovers the trees, recomputes domain filters, checks
capacity generation, repeats each native product and checks the LRAT
proofs in Lean. The modes `native` and `lean` select the corresponding
extra checks separately. The optional `sat` mode reconstructs the
historical budget solver queries in a fresh directory. Timing and
solver version may affect those searches. The fixed records and
proofs are sufficient to replay the results.

At the repository root use the official checker and pinned toolchain.

```bash
LEAN_NUM_THREADS=1 KERNEL_REPLAY_BATCH_SIZE=1 KERNEL_REPLAY_JOBS=1 \
  python3 tools/verify.py --changed 547c202ded27f8ca805f3e1953d1074fa4999a63
```

[Verification log](../evidence/gate46.log) and
[structured receipt](../evidence/check46.json) cover the changed source
only. The recorded commit is the checkout before publication. The
final gate reuses previously accepted module hashes. After early
parallel builds exceeded memory and one module failed kernel replay
without a diagnostic, the three large row calculations were divided
into groups of eight entries. No cases were dropped.

To continue, choose one of these independent searches.

```bash
bash run.sh resume
bash run.sh resume-budget
bash run.sh resume-49
```

The first reconstructs all 144 paired-monitor models and their learned
clauses without invoking the product checker on those rejected models.
It continues for 32 new queries from seed 21847. The next formula has
29,024 variables, 90,911 clauses and SHA-256
`a52bd58c9440f8a35de76f624e2cd51a1748d3da1e30adfc2ca73b6e6b42eb33`.
The second builds a 152-state query with all prior paths including
both larger-budget model sets and starts at seed 22501. The third continues the 49-state
search from seed 22633, with 39,197 variables and 107,962 clauses at
SHA-256 `3c99eb3063da5b53b5b529aa5965cacf62c10da662162a9ee6ef5e0b79a67c71`.
Each preserves a synthesis directory. Keep the model history and check for new work
before advancing either position.

Next, lift the guarded implications from single observed proper prefixes
to all named states compatible with each prefix. For the separate
cardinality argument, test new state cases under the inherited
equalities and port the extra layers into Lean. A possible exact
completion must still be converted to the literal Boolean data and
checked together with its soundness application.
