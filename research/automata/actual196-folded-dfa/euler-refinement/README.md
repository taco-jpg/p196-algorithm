# Euler exchanges and recency memory for the actual decimal 196

**UNDECIDED.** The target is the
[Boolean checker for the literal 196 seed](../../../../lean/P196/Automata/Actual196/FoldedDFA/Actual196Certificate.lean).
This checkpoint continues the [factor-refinement search](../factor-refinement/README.md).
It also integrates the earlier immutable checkpoint `8a47ba5948e6d0e9b369312d998957463b6407fa`.
Both of that checkpoint's Lean arithmetic endpoints passed a subsequent replay with Lean 4.19.0.

## Position-dependent bigram counts

A projected token is an edge of the fixed depth-six filter. Lift a
projected vertex by its preceding (k-1) edge tokens and its position
modulo the chosen period. A path through this lift has a multiset
of edges. Each lifted edge contributes a projected length-(k)
factor with its ending-position residue. Any Euler trail through the
same multigraph between the same endpoints preserves these counts.
The unchanged exterior words fix the crossing factors at the two
boundaries. The independent witness checker compares every required
factor histogram directly, including the smaller factor lengths.

The search uses deterministic seeded shuffles of adjacency lists.
These are finite samples of Euler trails. Its optional dive mode
also explores exact reverse-and-add steps between substitutions.
A dive to a later term retains every intermediate folded word in
the trace. Such a step therefore uses the same acceptance-transport
condition as a nontrivial exchange, with identical observer inputs.

The following verified chains give obstructions over the fixed
depth-six filter. The observer also sees the final projected state,
center slot, exact folded length, and the listed exterior tokens.

| Position period for complete projected bigram counts | Actual orbit index | First and last projected tokens preserved | Trace links | Nontrivial exchanges | Steps from final substitute to a palindrome |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 94 | 5 and 5 | 16 | 6 | 21 |
| 3 | 76 | 6 and 3 | 46 | 10 | 9 |
| 4 | 63 | 6 and 2 | 39 | 7 | 19 |

For each link, acceptance is transported across equal observer values
and then propagated by reverse-and-add closure. An accepted palindrome
at the endpoint contradicts safety. The replay checks the original
196 orbit, final state, center, widths, exteriors, factor histograms,
and all decimal steps independently. Lean 4.19.0 checked the arithmetic
steps and all three conditional contradictions. The reported axioms
were `propext` and `Quot.sound`. The Lean source treats each verified
alias as an acceptance-transport hypothesis.

The exact bounds and outcomes of each sampled search are in
[the result files](results). Searches with longer factors and with
position periods 6, 8 and 12 reached their recorded bounds without a
contradiction. A finite queue exhaustion concerns that sampled
exchange procedure.

## Order-sensitive table search

Each experimental transition table augments the depth-five or depth-six
filter by the longest suffix that starts a marked factor and the identity
of the latest completed marked factor. The table also carries the
literal prefix guards learned from earlier witnessed refutations.
Changing the order of the marked factors can change the register even
when the factor histograms agree. Marker pairs of lengths two, three
and four are ranked by their ability to distinguish verified aliases.
The final depth-six batch also uses the new period-two Euler witness
to rank markers.

The exact terminal procedure searches for full safety and successor
closure from cells forced by the actual 196 seed. A preliminary exact
negative screen scans valid folded words of at most five pairs in cells
of actual orbit terms 0 through 125. It checks for a palindrome within
66 steps and saves up to one proof per short prefix. Each recorded
proof refutes the whole transition table, since all acceptance masks
consistent with safety and successor closure must accept the actual
orbit. The table bound is 2,500,000 states. If the finite screen clears,
the native terminal search uses a product cap of 3,000,000 and a
105-second wall limit. Canonical hashes and historical size guards
screen out earlier tables before native testing.

The proof replay checks 17 new refuted tables and 3,872 arithmetic
paths. The continuation files preserve the accumulated prefix guards.
Future searches can start with these guards, prune markers that agree
on all recorded aliases, and increase the native closure budget for
tables whose short screen clears. No table has supplied a positive
terminal completion in this run. A completion must still pass the
original Boolean checker, its soundness application, pinned Lean,
and the repository verifier.

## Reproduce

```sh
bash run.sh quick
bash run.sh tables
bash run.sh native
LEAN=/path/to/lean P196_LEAN_OBJECTS=/path/to/checked/objects bash run.sh lean
```

Quick replay checks the arithmetic chains and product cells directly.
Table replay also reconstructs the canonical transition matrices.
Native replay repeats the sampled trail searches and the terminal
procedure where it supplied a result. Lean replay generates the
proof source and checks its arithmetic and conditional endpoints.
Python 3.12 and GNU C++20 were used.


## Canonical placement and verification boundary

The mathematical statements, algorithms, resource flags, results and original verification claims above are preserved from the fixed original publication. This migration changes only the checker Markdown link in this README and adds this boundary. The adjacent scripts and inactive `.lean.in` templates retain their complete bytes; factor/euler sibling imports, monitor dependencies and the fifteen archive parts retain their original layout. Their canonical dependencies are recorded in the [intake origin map](../source-history/factor-euler-refinement/ORIGIN_MAP.json). No replay, search, native proof or canonical admission is performed by this intake. The [literal original README](../source-history/factor-euler-refinement/euler-README-original.md) retains the original path spelling. The sole global backlog is [docs/OPEN_PROBLEMS.md](../../../../docs/OPEN_PROBLEMS.md#authoritative-obligation-table).
