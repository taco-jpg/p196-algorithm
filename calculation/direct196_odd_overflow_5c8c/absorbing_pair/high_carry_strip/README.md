# Seven-row high-carry condition: source-only evidence

The new Lean source and two exact full-type audits are frozen at
b7c62e960496e5202d976bc15b1d26ec4db74087.
The theorem couples the original P,L,K,J,I,H,G transitions and yields
5 <= H.low + H.delay.toNat. It rejects only a required NEXT column.
It does not assert a centre trap, actual196 reachability or an all-width exclusion.

The saved-only scan removes 48 of 578 old unresolved mask7 endpoints:
24 at depth20 and24 at depth22. It removes none of the102 mask7 cut23 states.
Those102 retain K ports(0,1), L.low1, J.low0, I.low1, and P.delay in{2,3,4,5};
the exact20 remaining relevant port patterns are retained in scan_cut23_fullmask.json.

The already-cached cut23 outgoing edges yield204 distinct unknown cut24 endpoints.
Twelve have the previously proved low trap at H/G, leaving192 nontrapped endpoints.
The new condition rejects24 of those192, leaving168 in18 relevant port patterns.
The records distinguish edge occurrences, distinct endpoints and full port patterns.
Every unknown outgoing relation remains unknown. No outgoing row was queried.

The coherent24-column control supplies240 original transitions and240 literal
coupled emissions, all fixed prefixes, the original Route on I indices2..8,
and K/I/G mask7. It avoids both raw pair-trap patterns at every stored boundary.
Its final unknown state has H.low+delay=1 and the other seven-row premises,
so the new SOURCE-ONLY theorem rules out a required25th column.
This is a prefix control, not a full physical word, ordinary realization,
actual196 occurrence, residue claim or S-to-R predecessor.

Counts and path arithmetic were checked with the preserved functions only.
No Lean, native replay, audit execution, original transition enumeration,
resource-option change, ref mutation or frozen-packet change occurred.
The20,000 recorded-edge cap remains exactly unchanged.

Reproduction inputs:
- complete raw stages through16: original55ef5993 and f6a7dccc retained m6,b0 data;
- extension stages17/18:028872c0106e533090102e1a10d51d380966d8e5;
- complete cached rows and partial-exclusion provenance:
  1e1a15a0355e0e45231890d122eeed3a530c6a9d;
- exact mask-aware dual-pruned records:
  fd52593c0b2db8180745e5135fae73f794c19f12.
analyzeSavedStates accepts the assembled pruning result and complete cache entries;
verifySavedNontrappedControl checks the preserved prefix against the original
saved-stage edges and complete cached rows. Neither computes outgoing rows.
