# Larger folded-DFA products and the 50-state cases

The decimal 196 conjecture remains open. This checkpoint continues the
actual-seed Boolean search from [shared prefix runs](../congruence-search/README.md).
It records new arithmetic case proofs, refinements of the four- and
five-step safety filters, and exact counterexamples for those refinements.

## Testing every 50-state history

The preceding checkpoint enumerated 4,048 fresh-state alternatives
at budget 50. It resolved 396 of the first 400. The new pass tested all
3,648 histories outside that first batch. It shared results only for
histories with the same set of named prefixes and the same set of
assumed prefix-state equalities, ignoring order and symmetry. The
checker independently compares those two sets for each reuse.
The pass checked 2,244 representatives and closed 3,595 histories.

For each representative, the case solver takes required equalities
from the earlier path and considers every possible state for the next
queried prefix among the 50 named states. Direct arithmetic witnesses
rule out listed assignments. Surviving assignments either branch
again or supply a joint trace that starts at an exact term of 196 and
ends at a palindrome on the next reverse-add step. The replay confirms
every replacement and forward step using ordinary decimal integers.
The first pass uses actual times through 190, with 1,400 queue items and
depth 60 for tentative tests and branching depth three. The independent
arithmetic and completeness checks replay the selected evidence.

The retry passes use the archived 33 additional candidate prefixes. The deeper arithmetic pass closed 49 of 57 remaining histories. The follow-up closed 20 of the remaining 45 histories. Two of its terminal contradictions use right congruence directly. A deeper retry on the first 16 representatives closed 30 of 30 histories. The separately capped retry resolved 32 of 57 before combining results. The targeted pass tested the last eight histories with the extra prefix pool and closed 0. The pass through actual time 380 capped each case at 2,500 search calls and supplied no further proof. The congruence pass checks that equal prefixes remain equal after the same next letter. This check can discard an assignment that would identify two basis states before spending time on arithmetic. All selected case leaves are replayed.

In total, **4,040 of 4,048** histories are closed. **8** remain open. The computational lower bound remains 50 states.

The [coverage record](coverage.json) gives exact historical branch keys
for any cases that remain unresolved. The cases use the preceding
separated-prefix construction. Only the earlier 46-state lower
bound has a Lean endpoint. This case analysis gives no existence
claim at the first open size.

## Candidate transition tables

The construction starts from the archived four-step or five-step safety
filter. A fiber is the set of refined states projecting to one source
state. The search names some slots using pairwise incompatible
prefixes and adds extra slots to fibers visited by literal actual
terms or by a learned path whose cells still agree in the projection.
A refined transition must project to the original transition. In
the selective trials, rows that read no recorded representative or
path prefix route to slot zero. Each query uses a new seed equal to
the initial seed plus the zero-based query index.

Unlike an unrestricted full product, the SAT encoding only allocates
choice variables where a transition can select multiple slots.
A prefix that must enter a singleton state or go to the default
slot uses constant labels. For a checked forbidden path, it suffices
to require unequal states at one of the path's substitutions.
The encoding uses the complete prefixes at each substitution. If
the source projection already distinguishes a pair, the particular
path cannot fail in that family. After learning the previous
five-step trial's paths, the adaptive trial grows the set of
selectable incoming rows and adds one further slot for each enabled
fiber. This is a different transition family with a larger budget.

| Family | Initial seed | Product cap | New tables | Complete products |
|---|---:|---:|---:|---:|
| Four-step | 23301 | 1,500,000 | 16 | 16 |
| Selective five-step | 23401 | 1,500,000 | 8 | 2 |
| Adaptive five-step | 23501 | 3,000,000 | 8 | 8 |

All runs used a 45-second solver limit per query and reached their model
limits. The 32 distinct tables yielded 512 checked path records.
The largest complete product had 2,252,574 nodes. Some records use three
successor edges, others four or five. The safety refutation is an
explicit palindrome at the end of the path, with exact acceptance
transfers at each preceding edge.

The sparse product checker is a patch to the existing complete
carry-product checker. It stores only visited carry triples and
encountered cell arcs, retaining the same enumeration order,
witness reconstruction, safety traversal and forward closure.
A regression compared dense and sparse output on four fixed
random transition tables with both a 100-node cap and a 1,500,000-node
cap, including both truncated and completed products. The native
replay regenerates the candidate product reports. The Python replay
verifies each reported counterexample by literal arithmetic.
Some first-pass five-step products stopped at the cap. Their explicit
counterexamples still reject those tables individually. A complete
product with no forbidden path would require a separate positive
certificate check in pinned Lean and under the repository verifier.

The SAT records reproduce every searched formula. Transition rows
are recovered losslessly from the saved choices and checked against
a digest of the full reachable table. The compact archives retain
the exact raw search paths. Candidate identity is checked up to
reachable-state relabeling against earlier searches.

## Reproduction and continuation

Use Bash, Python 3 with NumPy, xz support, a C++20 compiler and
CaDiCaL 2.1.3 for continuing synthesis. The full-graph replay uses
the same sparse checking bounds as the searches.

```bash
bash run.sh quick
bash run.sh native
bash run.sh resume
bash run.sh cases-next
```

The quick run checks case coverage, formulas, reconstructed tables
and decimal counterexamples. Native replay additionally regenerates
the full product reports. The resume mode reconstructs the adaptive
five-step search and continues from its saved model history.
Some products can require several GB of memory.

The next adaptive formula has 10,216 variables and 62,197 clauses.
Its SHA-256 is
`74941818b560684252957bbe6b3def167ee2419da13c3cb069165fae8175c7e9`.
The continuation starts with seed 23509. A further experiment can use
the latest conflict paths to activate new rows while increasing the
width of the fibers where those paths force different prefixes.
The case search can advance from the exact open keys in
[coverage.json](coverage.json).

The goal remains a concrete witness accepted by
`Agent104.DFASafety.checkBooleanCertificate196` and its soundness
application to the original conjecture. No exact completion or
actual-orbit palindrome was found in these experiments.

The [longer prefix scan](extra_pool.py) supplies [21 additional
queries](extra-pool.json) for the eight histories left by the deeper
retry. Run `bash run.sh cases-next` to use them with the verified
case evidence and a 45,000-call budget per history. Its arithmetic
search uses actual times through 380. The additional pool consists
only of observed prefixes and does not itself exclude any case.
