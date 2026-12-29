# Minimal states and long suffixes for the folded 196 monitor

The universal impossibility statement remains open. No certificate is supplied.
This directory preserves research separately from the active build.

## Verified reductions

The canonical import base was `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`.
The files in `verified/` are byte copies of the successful CI inputs.
Each declaration in the logs was compiled with Lean 4.19.0, replayed with
lean4checker, and audited again from an importing module. The two aggregate
jobs also include unrelated failures. Only the logged module passes apply here.

* [StateContraction](verified/StateContraction.lean.in) uses the original
  TerminalSaturation arithmetic edges and the literal folded seed. For a
  pair of states p and q, it also allows moving either way between the
  terminal cells reached from p and q by any common suffix in 0 through
  18 and any of the eleven centers. A path from the seed to a forbidden
  cell exists exactly when no passing final mask on these transitions
  gives p and q equal right languages. If any distinct pair lacks such a
  path, `descend` constructs a passing machine one state smaller. The
  larger index is removed, preserving zero as the start state. Padding
  justifies testing minimality against only the preceding size.
* [StateCollisions](verified/StateCollisions.lean.in) uses the original
  Boolean completeness theorem and ForcedTransitionCollisions.Letters.
  For every x from 0 through 17, a smallest passing machine would have a
  pair of different states merged by x. A single finite list of suffix
  tests for that pair works for every passing reassignment of final bits.
  None of the suffixes starts with x. Which test distinguishes the pair
  may depend on the assignment. Different x may require different pairs.
  [Both replay records](evidence/state-contraction-and-collisions.log)
  include the exact source and object hashes.
* [StateTail](verified/StateTail.lean.in) minimizes among machines agreeing
  on all sufficiently long bounded words, including all valid center
  queries. In this minimization, a state reached only by bounded-length
  inputs is distinguished from each other state by arbitrarily long
  suffixes. Here even state zero can be removed by changing representatives.
  For an original passing machine, the resulting machine is closed and safe
  at sufficiently large widths and agrees there with the original.
  It need not accept the seed. See [the six endpoint audits](evidence/state-tail.log).

## Remaining obligation

The exact all-size statement is equivalent, by `StateContraction.reduction`,
to proving that every passing transition table has at least one distinct
pair with no path of the stated kind. Neither the existing [46-state
theorem](../../../../lean/P196/FoldedDFAMonitor/FortySixStateLowerBound/All.lean)
nor the [computational 50-state result](../congruence-search/README.md)
yields this merge. A path using exchanges need not be a literal orbit.
Only the arithmetic edges and the forbidden endpoint are physical assertions.
The result on long suffixes distinguishes abstract states and makes no
claim that their individual continuations reach palindromes.

## Suffix control experiment

Run `node diagnostics/control.mjs`. The recorded [output](diagnostics/result.jsonl)
came from the same JavaScript in a hosted V8 isolate with the print function
collecting lines. It covers all k-pair suffixes at k = 1, 2 and 3, including
all eleven centers. A node is initially marked if all coefficients are low.
At later depths a node is marked if some physically realizable choice of
exterior makes its next suffix a previously marked node. Each round uses only
the preceding marked set. Growth alone sufficed at depths 3, 5 and 8. Every
chosen edge and every low ending was separately checked by literal decimal
normalization with exteriors of lengths 3 and 9. The test counts include both
lengths. Tables may differ between rounds allowing and excluding nongrowth.

The experiment targets acceptance depending on a fixed suffix, center and
total length. It does not establish a uniform bound, or imply that an arbitrary
finite automaton ignores the exterior. Files in `drafts/` include failed or
pending inputs. Only exact copies under `verified/` are marked checked.
