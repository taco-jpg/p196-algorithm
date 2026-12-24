# Full 684-row triple-prefix projection
Status: UNCOMPILED source packet; no graph query or finite-domain execution.
The only Lean import is accepted `P196.PeriodicCapReturn.RightRootDomain`.
`Full684TriplePrefix.lean.txt` proposes four endpoints listed in `ENDPOINTS.json`.
The original premise is `RightCaps 684 (fun t => tile t s) R`, with `4 <= (R 0).length`.
Each edge inspects the bulk word 和 four actual free source cells.
Its witnesses are the actual fourth source cell 和 the reverse carry of the remaining suffix.
It retains the complete target prefix, including all three free target cells.
All 684 row indices remain independent; the closing index is `(t+1)%684`.
The fixed high-left fields 和 one-cell target-left bound come from existing frame definitions.
The source types the physical frame alias explicitly 和 adds no existential Decidable instance.
Existing pair/local23 work is preserved; scoped reuse 和 search limits are in `DEDUP.json`.
Source, scope, dependency pins 和 proposed registry are retained; canonical acceptance remains pending.
