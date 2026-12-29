# Equal-length exterior controls

[Lean source](verified/ExteriorControl.lean.in) and [independent replay](evidence/exterior-control.log)
cover six declarations. The sole direct dependency is
[OrbitCuts](https://github.com/taco-jpg/p196-algorithm/blob/2de285f8b34e8f51973e40a4fb413507fad101e0/research/checkpoints/actual196-synchronized-cuts-590/drafts/02/OrbitCuts.lean.txt)
from lane 590. As with the other verified files here, remove the trailing
`.in` and use the declared module name on the pinned base in the receipt.

## What transfers to the original DFA

Each of the four flat ports and forty growth ports is attainable at every
exterior length m ≥ 3. A port fixes the outer growth flag, the entering
low carry and reflected high carry, and, for growth, the pending high digit.
The proof constructs a concrete prefix of folded pairs. It uses no
assumption on acceptance of that prefix.

A `Hop` remembers the carried output including the possible odd terminal
extra pair. It may retain only a suffix by returning some output pairs to
the exterior. The theorem `realize` produces a genuine arithmetic step
for each such hop with any specified input exterior length m ≥ 3.
The output exterior length is at least m.

Take any path of hops retaining at least k pairs at every node. Suppose
the last node permits a forbidden extension for each exterior length m ≥ 3.
If the first node has a legal accepted extension at any such length, then
`trap_splits` supplies two legal words with the same center, a common suffix
of at least k pairs and equally long exteriors, one accepted and one
rejected. The rejecting word is obtained from a forbidden ending or a
failure of the chosen new exterior to be accepted. Only the first case
asserts an actual forbidden ending. The words force two different states
even after the common suffix by `split_action`.

The transfer is uniform in k. The [finite experiments](diagnostics/result.jsonl)
do not prove the required paths exist for every k. Even arbitrarily long
distinguishing suffixes can occur in a fixed finite machine. Further
separation is required for an unrestricted size lower bound.
