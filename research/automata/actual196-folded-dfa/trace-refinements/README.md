# Trace refinements for the actual decimal 196 Boolean folded DFA

**UNDECIDED.** The target is a concrete witness for
[`Agent104.DFASafety.checkBooleanCertificate196`](../../../../lean/P196/Automata/Actual196/FoldedDFA/Actual196Certificate.lean)
and the resulting all-time conjecture through its Lean soundness theorem.
Every rejection here has a finite arithmetic proof for its specific transition
table. The 50-state computational lower bound and the eight remaining
50-state histories still have the scope described in
[the previous checkpoint](../sparse-products/README.md).

## Fixed-transition refinements

Start with the depth-five and depth-six safety filters from the checked
second-round archive. A folded word has one letter for each farthest-first
pair sum, followed by one letter for the center slot. A table with 19
transitions per state reads the pair sums. Its acceptance variables are the
11 center slots per state. Any safe successor-closed language containing
196 must accept every actual orbit word. Once the table identifies two
folded words in the same state and center slot, it must give them the same
acceptance value. Therefore a chain alternating such identifications with
exact decimal reverse-and-add, ending at a word whose orbit hits a
palindrome, excludes every accepting mask for that table.

The initial refinement clones only the states visited by actual prefixes and
saved short negative paths. The second coordinate is a residue with between
three and nine classes. It updates by one of two deterministic rules. It
returns to zero outside the selected states. If the current projected state
is `q`, the next projected state is `r`, the zero-based letter is `x`,
the residue is `k`, the modulus is `m` and the bias is `b`, the two
update rules are `k + x + 1 + (q mod m)*b` and
`2*k + x*x + 1 + (r mod m)*b`, each reduced modulo `m`. Additional experiments give
certain exact prefixes their own states in a trie, or remember the number of
folded pairs up to a fixed cutoff. All tables are complete over all 19 letters.
These constructions preserve the projected transition of the original table.

The overlay experiments isolate the final mismatched prefix from each
arithmetic witness. The new trie states prevent that exact substitution
in later iterations of the same recipe. The batch variants enumerate all
valid folded words of up to three or four pairs, respectively. They include
every word that takes at most 33 reverse-and-add steps to hit a palindrome.
The checker records every collision of that finite set with the acceptance
cells of actual terms 0 through 125. After the finite pass has no collision,
the terminal checker can still force a new cell by successor closure,
or discover a longer negative orbit. The graph search uses a cap of
3,000,000 product nodes and the per-construction wall limits in the
[recipes](length-batch6/config.json). The positive outcome would require an
exhausted full closure product and the full one-step safety check. The finite
negative scan alone cannot produce a positive result.

The seven recipes exclude 58 distinct new tables. They preserve 7,389 literal
witnesses, counted per tested table. The largest table has 1,796,612 reachable
states. The three-pair batch collected 2,853 direct collisions across its first
two tables and then found ten further refutations through the terminal checker.
The four-pair length-and-trie batch also produced successor chains after the
finite direct scan cleared. The [machine-readable summary](summary.json)
gives counts per recipe.
The transition identity is the SHA-256 of the breadth-first-numbered
transition matrix in row-major little-endian unsigned 32-bit format. The
source filters, deterministic recipes, and witness transcript are a lossless
representation. The batches generate their finite negative sets using
integer arithmetic. For every retained proof, the replay then independently
checks the starting actual orbit term, each table and center equality, each
reverse-and-add step, and the final palindrome. A proof annotated with
distance `d` takes `d + 1` steps from its final substituted word.

In round 4 of the length-and-trie batch, the seed orbit at index 16 has
value 897100798 and folded word `qsobB`. The table identifies it with
`bgrpB`, which represents 169906800. The latter's successor is 178516761,
with folded word `cnplC`. The table identifies that word with `bahqC`,
which represents 107917000 and reaches the palindrome 1548912442198451
in 19 reverse-and-add steps. The entire chain is enough to rule out that
table even though the finite scan found no direct collision with an
actual orbit cell in that round.

## Open 50-state cases

Combine histories with identical sets of named representatives and assumed
equalities. This leaves five groups covering the eight open histories.
Each group supposes that its 50 representatives name 50 distinct states,
so every prefix must reach one of those states. For each selected prefix,
try equating it to each representative using exact arithmetic traces.
Retain a prefix when the search excludes at least 40 of its possible
destinations. Check pairs with overlapping remaining destinations for
extra conflicts. The limits are 40 selected prefixes, 560 arithmetic search
nodes and 47 trace operations for a prefix-to-representative trial, and
1,600 nodes and 55 trace operations for a selected prefix pair. Replay
checks every recorded trace under precisely its group assumptions and the
extra equality being excluded.

The SAT formula uses full deterministic 19-letter rows, shared prefix runs,
the case assumptions, the proved separations, and the actual terms and
arithmetic implications in the model transcript. The product cap is 1,500,000 and the actual orbit horizon
is 125 steps. The recorded 50-state tables were checked against the prior table history before evaluation. The
full reverse-and-add quotient supplies closure implications and the terminal
safety exclusion of each refutation. Groups 2 through 4 collect up to 60
paths in each of two quotient witness orderings. They also search for a
joint arithmetic conflict among mapped prefixes. The latter pass uses up
to 14,000 search nodes and 68 trace operations per candidate. A successful
trace yields a clause requiring at least one of the newly used equality
assumptions to fail. This can exclude assignments that survive the unary
tests. Every logged model assignment, implied clause, and retained witness
is replayable. The SAT formulas are necessary conditions under their named
hypotheses. Their satisfiable assignments still require full safety and
successor closure and, on success, the original Lean checker.

## Reproduce or continue

Run from this directory.

```sh
bash run.sh quick
bash run.sh native
CADICAL=/path/to/cadical bash run.sh resume 2 8 90
```

`quick` regenerates the large transition matrices, checks the arithmetic
witnesses, verifies the 50-state SAT assignments and traces, and reconstructs
the next formulas. `native` also runs the terminal/product search engines
again. It needs GNU C++20, Python 3.11 or later, and the archives and patches
in the enclosing checkpoint. `resume` preserves an isolated replay
directory and takes a prefix group, additional round budget, and SAT
wall limit in seconds. The original SAT round budgets and exact equations
are in each group's configuration and replay files. A SAT wall limit
leaves the next position open.

For the large-table search, carry forward the trie exceptions from
`length-batch6/records.jsonl` and expand the negative pool using exact
closure-derived rejected words. Preserve previous table identities before
testing a new candidate. For the 50-state search, pair a joint-equality
clause with the exact global two-step safety monitor, or test one group's
next formula at a longer budget. Verify a future claimed UNSAT by a checked
proof for the exact regenerated CNF. A putative positive product completion
still needs a concrete Boolean certificate and its soundness application
in pinned Lean and the repository verifier.

## Publication and canonical placement

The searches and replays described above are observations from the exact original publication. This placement preserves their source, compressed data, recorded outcomes and reproduction commands without rerunning the computations or granting current native credit. Exact original identities and literal README bytes are retained in [the provenance record](../source-history/trace-and-monitor-refinements/README.md).
