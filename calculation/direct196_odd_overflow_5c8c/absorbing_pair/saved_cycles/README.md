# Saved mask7 graph after two trap polarities and two delay bounds

This checkpoint uses ONLY already-recorded original edges. There are6,082
complete cached outgoing rows and17,670 edges in that deduplicated complete
relation; the original recorded-edge budget remains20,000. The separately
partial outgoing row is not promoted to a complete row. No query was made.

All fixed prefixes are consumed before these saved starting frontiers.
The earlier finite-dead pruning of those frontiers retains its actual-root
cut>=23 premise. The present reachability calculation removes states matching
the source-only high/low traps or the source-only three/seven-row delay
contradictions. Applying those mathematical filters to a physical path still
requires their original cut/next-column hypotheses; the computation creates
no ordinary history or new acceptance.

Results on the represented relation:
- m5,b0:72 reachable mask7 nodes; all72 outgoing rows are unknown.
- m6,b0:383 reachable mask7 nodes,86 known and297 unknown;494 retained mask7 edges.
- m5,b11:all198 starting states are removed by the existing trap criterion.
No represented mask7 cycle or self-loop remains. Exact reverse topological
orders are preserved and independently checked against every retained edge.
Known outgoing relations are fully represented; unknown relations remain open.

All19 contributors to the earlier balanced-edge obstruction have the original
F/E trapped source ports and are removed. Its previous arithmetic obstruction
therefore does not apply to this restricted graph.

An exact integer score fitted to the surviving saved edges is
  rank =63+10*P.delay+33*L.low+5*H.delay+18*G.high-7*F.delay.
Every one of the494 retained mask7 edges decreases this score by at least58
(maximum122). The fit was converted to integer coefficients and independently
checked. The90 distinct projected change tuples are retained. Under original
bounded bits/delays the score lies in[0,249]. The accompanying three-endpoint
Lean draft proves only that range, the90 exact arithmetic checks, and the
conditional drop when a change belongs to that list. It is uncompiled.

This is NOT a universal ranking or an all-width exclusion. In particular,
the already-saved zero-port self-loop from the94c207a control keeps this score
at63 and avoids all four local predicates; no compatible fixed prefix/mask
provenance was established for that abstract loop. A useful universal rule
would require an additional provable reachability invariant. No assertion is
made that an unknown edge satisfies the fitted inequality.

The stored node depth is the first discovered depth from each starting frontier,
not a bound on all possible physical arrival depths. Low-mask paths can cycle
before acquiring all three high witnesses. No depth>=23 claim follows merely
from the observed acyclicity or the saved maximum mask7 path length2.

The three-row saved-state counts are retained alongside this graph:
48/102 cut23 mask7 states meet its small-delay obstruction, all already cached
zero-outdegree. It also matches48 previously unknown mask7 endpoints, disjoint
from the seven-row48, so the combined old-unknown count is96/578. The exact
port patterns and endpoint inventories remain available.

No compiler, replay, workflow, ref change or resource-limit increase occurred.
The frozen follower11 six-module/twelve-endpoint packet is unchanged.
