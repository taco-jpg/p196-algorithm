# Prefix completion and the 71-state budget

**The decimal 196 conjecture remains undecided.**

The unrestricted budget search excludes every actual-196 Boolean DFA of at
most **71 states** that projects onto [the fixed 45-state table][base45].
Thus a passing DFA over this fixed quotient needs at least **72 states**. The
fixed 49-state quotient [retains its 66-state requirement][budgets]. The
unrestricted global lower bound remains 45 states.

## Exact budget exclusion

The search retains the 63 mandatory slots obtained from arithmetic prefix
cliques for the 45-state quotient and permits at most eight additional
slots across all fibers. It uses the earlier [state-budget encoding][budgets]
with unrestricted transition maps over the quotient. All 14 distinct new
tables were checked by the full carry quotient with the literal seed 196.
Each table yielded 16 arithmetic paths to forbidden terminal cells, for 224
paths in total. Each path independently requires that some pair of equal
DFA states split. The final formula has SHA-256
`5f903c89027ff935e35b632ab0db5a3ee090a3b04b744c9e450330a8aff15ca2`.
The exact refutation is in
[edge-71.lrat.xz](edges/proofs/edge-71.lrat.xz). The independent RUP checker
accepted 61,103 additions and the final contradiction. Lean 4.19.0's LRAT
checker accepted 83,642 proof actions.

The replay checks the exact generated CNF. The conclusion about automata
uses the projection, budget and arithmetic-cut arguments in [the previous
checkpoint][budgets]. The LRAT check concerns this CNF. The changed-source
repository verifier checks the separately stated Lean completion theorem.

## Observed-prefix synthesis

A new encoding starts from one active tag per observed prefix, using the
same fiber minima and total budget. It allocates no transition-table
variables. If two observed extensions by the same letter have equivalent
source labels, their output labels must also agree. To express this, a
fresh variable is forced true when the two sources select the same slot.
When true, that variable forces the two targets to have equal slots.
These clauses hold in every deterministic refinement under that budget.

When all observed edges agree, they determine part of a transition
function. The remaining entries can use any active slot in the required
quotient fiber. [The Lean completion theorem][lean] proves the extension
and proves by induction that replay agrees on every observed word.
This completion only supplies candidate transitions. The full carry
quotient must still check all arithmetic safety and successor obligations
before acceptance rows can be claimed.

Over [the 49-state quotient][base49], 62 slots are mandatory and four
additional slots were allowed. The observed-prefix run learned 14,336
congruence implications in 112 rounds from 2,205 inherited cuts. Every
SAT model in the run exhibited an observed-edge conflict. The round
limit left a reproducible formula and no completed table or new
exclusion for this quotient. The audit rebuilds the exact sequence of
formulas and independently checks the premises needed to add each
congruence implication.

## Reproduction and continuation

Run from this directory with Python 3.12 and Bash. The native and synthesis
modes also require a C++20 compiler. The synthesis runs used CaDiCaL 2.1.3
from the pinned Lean toolchain, with recorded seeds and per-solve time
limits. Exact runtime outcomes can vary across machines.

```bash
bash run.sh
LEAN=/path/to/lean-4.19.0/bin/lean bash run.sh lean
bash run.sh native
CADICAL=/path/to/cadical bash run.sh sat
CADICAL=/path/to/cadical bash run.sh resume
```

The default replay regenerates the 14 models from their stored assignments,
checks every arithmetic witness, rebuilds both formula trails and verifies
the compressed refutation. The native mode compares all 14 quotient
reports to fresh complete computations. The final command starts after the
112 archived rounds, increases the batch from 128 to 512 and gives the
solver 24 seconds per round. The next experiment on the 45-state base is
an unrestricted budget of 72 states seeded with the 224 new arithmetic
paths.

[base45]: ../shortest-terminal-paths/models/k45p72/000.json
[base49]: ../shortest-terminal-paths/models/k50p48/000.json
[budgets]: ../budget-covers/README.md
[lean]: ../../../../lean/P196/Automata/Actual196/FoldedDFA/TerminalSaturation/ObservedPrefixCompletion.lean
