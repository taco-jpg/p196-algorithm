# Actual cap necessity of retained forward prefix domains

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source e3daa7fa3883510d57441a65b93c2f9e4057f73a. P196 remains unresolved.

The saved four-cell computation already recorded forward domain sizes
[106,66,26,39,13,20,17,31,12] at phases45..53, against backward sizes
[106,66,51,77,33,58,20,38,19]. This contribution formalizes their necessity for
the original capsB using accepted finite prefix lemmas; it adds no census.

For every accepted original cap with width>=4, every b in{0,80,160}, every s
from45 through53, the actual row (b+s) has its first profileWidth(s) coefficients
in forwardDomain(s). Actual rows and actual suffix carries remain independent.
The target's old backward-domain membership is an essential premise in each
successor check. All636 saved source/carry cases are ordinary Lean kernel
decisions, followed by induction through the eight actual partial edges.
The source-domain membership follows from the previous actual row.

PrefixWindowForwardTable supplies two Boolean consumers at width23 under
AssignmentAgrees, with coefficientId(t,j)=23*t+j. The actual t remains in every
ID. Binary/CNF serializer correctness is outside this statement.

## Exact computational control

Independent original-primitive replay matched all636 retained source/carry
cases. Snapshot control starts from the complete current06d4 profile closure
and, separately, the stronger closure including all240 fourth-inner tables
and inner-only physical support. All four cases remove exactly48 values
in15 variables:36 direct X coefficients and 12 physical digits (6U,6V).
All four changed-coordinate lists are identical. The digit gains are:
U[b+49][2] loses1,3; V[b+49][2] loses2,4, for b=0,80,160.
A second forward pass adds0; re-enforcing prior inner operators adds0.
There is no new singleton, contradiction, cursor move, or native-query change.
The strongest root retains193957 candidate values; its cursor retains182853.
These are computational snapshot counts, not universal theorems about masks.

Complete saved inputs, code, arrays, deltas and receipt:
https://github.com/taco-jpg/p196-algorithm/tree/de902e559b4d63a4754cccf54a80b51b8fbf6e92/research/checkpoints/494839-forward-profile-control
Receipt SHA256:6a32dafd6c66e7a34a4b3b23c879314ab72a6095b92919cf5c3ea9c81f1a5557.
Archive SHA256:48f4f840557720abad2887e8cd8babe3f1cca532162c34e28570520c4b710a7d.

## Exact source and dependencies

Forward SHA256:7cc1176d0fabc81bfc671b90a2ac09800d837ae1b5faa8c94f809a397417a777.
Caps alias SHA256:e62378862d01e2cebc26ce0e2755ceb46a14cd5fe92c9046d5432ea64c72ed7f.
ForwardTable SHA256:bb12bf49bc5a953de1e1100f5f4204df10394c46861ee9fe0b71578aaede76eb.
Initial finite source3c80d653 passed run51541557496; no alternative finite proof
is substituted. Existing backward tables and both width shifts are retained.
The general paired-end support is already verified on main. Its snapshot gains
are all reproduced by inner-only physical conditioning; no outer-end or modulo11
benefit has been observed.

Actual source snapshots, primitive replay, original data and independent review:
research/checkpoints/494839-w20-prefix-forward.
No cap witness, original196 reachability, complete construction exclusion,
SAT/UNSAT result, or P196 decision is supplied.

<!-- w20-predecessor-integration:start -->

## Canonical predecessor integration

Verification: source `a7842ebfc74bd383b390c66d07fd2092c1526cfc` against main `f53d96cfc8711d27bf2c3088667bcd0af26a66ed` passed the unchanged canonical gate for 50 selected modules, 19 groups and 133 endpoints. 40 modules reused exact previously accepted object keys; 10 received fresh official replay. The37 prior module keys remain byte-identical. Their original mathematical run remains a whole-run failure followed by a separately successful maintenance publication. Thirteen additional selected source modules supply the additional28 endpoints; the independently accepted MovingNineTail leaf is retained with its actual saved object, ledger and resource provenance. The two Ports modules retain the exact keys authenticated by their original passed canonical receipt and actual objects; their original serialized ledger was unavailable and is not claimed to have been archived. Their later maintenance failure remains explicit. Two unchanged peer dependencies retain their exact original accepted object keys; no replay-ledger entries were synthesized for them. Current recognized compilation/replay invocations ran under one worker and6GiB virtual memory. Known prior-plus-failed-attempt-plus-current per-module costs satisfied the1200-second resource bound. The exact failed run51629277338 remains failed; its seven compiled fresh objects were restored as unaccepted and received their first official replays here, while three missing objects were built after the two reviewed proof-body repairs. All84 matching restored object identities and their measured failed-attempt costs were retained. Costs from failed sources without reusable objects remain separate history. Ports prior costs are conservative32-second and17-second bounds from the original complete log; that historical run used an8GiB limit, and its exact per-module replay time and replay RSS remain unknown. Two historical exact-key reuses retain explicitly unresolved earlier cost and received no new invocation; no zero lifetime cost is claimed. The predecessor-five no16 endpoint retains its explicit fourth-coordinate lower-bound premise. The unconditional endpoints remain limited to their exact stated bounds. All registered hypotheses remain explicit. No cap witness or P196 resolution is asserted.

[Canonical receipt](../../research/W20PredecessorIntegration/verification.json) · [Source manifest](../../research/W20PredecessorIntegration/source_manifest.json) · [Actual cache binding](../../research/W20PredecessorIntegration/cache-binding.json)

<!-- w20-predecessor-integration:end -->

<!-- accepted50-publication:start -->

## Original accepted50 evidence and metadata recovery

The original source a7842ebfc74bd383b390c66d07fd2092c1526cfc passed the unchanged canonical mathematical gate for 50 modules, 19 groups, and 133 endpoints, with 40 prior accepted-key reuses and 10 first official replays. Its resource gate also passed. Original run 51635424665 remains a whole-run failure because the later Ports checkpoint report-path audit failed. This separate publication-only maintenance is passed. No Lean compilation, kernel replay, or verifier run is repeated here.

The report's canonical integration text was regenerated with the exact original report formatter and authenticated raw receipts, because the original artifact did not include the generated Markdown reports. All original proof, resource, archive, and serialized-ledger bytes are preserved separately. The full87 closure keeps its original pre-acceptance partial-artifact label. No cap witness or P196 resolution is asserted.

[Original canonical receipt](../../research/W20PredecessorIntegration/verification.json) · [Original resources](../../research/W20PredecessorIntegration/resource-monitor.json) · [Publication recovery](../../research/W20Accepted50Publication/publication.json)

<!-- accepted50-publication:end -->
