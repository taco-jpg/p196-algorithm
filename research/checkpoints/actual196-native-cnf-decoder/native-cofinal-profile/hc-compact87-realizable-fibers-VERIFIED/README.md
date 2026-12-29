# Exact realizable memory-state fibers in the restricted compact87 source cell

The selected descending original source cell is HC (compact87, first-head21, second-center28), packed368908, terminal slot4. Fixed C target packed5993, terminal slot7, with strictly lower C rank for both source parities.

## Exact backward language, not a full lattice

`compact87_gate` checks all 223×19 original compact transitions in twelve disjoint bounded row chunks. Its precise target-specific backward cone has five states and eight labelled directed edges:

| Start | Letter | End |
|---:|---:|---:|
|0|5|5|
|5|10|25|
|5|15|26|
|26|9|26|
|26|15|25|
|25|5|87|
|87|0|87|
|87|5|5|

The exact original-language description is the paths from 0 to 87 in this five-state graph, i.e. one block 5(10 or 15·9*·15)5, then any sequence of zero letters and such blocks. This graph is not inferred from a finite word-length experiment. `core87_source_counts` proves all alphabet-valid words ending at compact87 have support only {0,5,9,10,15}, count5 = 2·count10 + count15, and count15 even. Thus unrestricted 19-direction Parikh matching is impossible for this source language.

## Original physical lifting preserves input order

Nine exact correlated mixed nodes refine the five compact states (including separate entrance/recurring variants). `core87_physical_gate` verifies every core continuation against unchanged original MixedArc; `core87_trace` reads the SAME input word xs in the literal original paired physical trace, with each q=5 or15 output11, each q=0,9,10 output0. Whenever xs reaches compact87, one extra zero reaches the fixed mixed anchor (1,368908,5993); further zeros are genuine original self-loops with matching carry and observers. `core87_suffix_link` proves original physical Link for xs++0^(n+1) to the corresponding output plus zeros, for every n, with the fixed terminal slots and no terminal extra.

## Exact finite graph criterion for physically realizable memory fibers

The auxiliary finite memory G is any original-alphabet DFA whose ZERO transition is injective (hence permutation on its finite states); the other letters may be noncommuting and even noninjective. `zero_action_exponent` supplies a simultaneous positive zero exponent. Append a positive even multiple of it to any source word reaching compact87. This preserves its entire G action, literal input order, and physical parity, and reaches arbitrary length with a genuine descending original Link. Thus `core87_action_local_cover` covers all cofinally physically realizable group-state/parity fibers at this one cell even though full source lattice matching is impossible.

`Core87Reach G` is exact finite graph reachability on the five reachable compact states × Fin K × Fin2. `core87_reach_iff_cofinal_fiber` proves reachable (87,g,r) **iff** original `CofinalActionPhys G core87CX r g`, using the finite graph's exact sound/complete arbitrary-word correspondence and the physical append-only lift. No need to enumerate unrealizable residues or arbitrary count vectors. This finite graph criterion is not a global rank-cover theorem.

The exploratory scalar diagnostic considered one selected distinct anchor, finding 272 reachable mixed vertices, a seven-node/twelve-edge SCC. It is NOT needed for any theorem: exact actual compact gates, mixed arc checks and inductive arbitrary-word lifting provide the verification. No claim about actual 196 occurrence, global HCActionCover, unrestricted DFA impossibility or 196 Lychrel proof.

## Verification

Four modules, 47 checked theorems plus 17 critical definitions. Strict original Lean4.19.0 compilation, official kernel replay of the exact unchanged retained objects and fresh imported signatures/axioms all exit0. Only propext, Classical.choice and Quot.sound. No sorry, admit or native_decide; detached immutable checkpoint and no new ref. Exact source/object hashes in the receipt.
