# Independent physical migration review evidence

This packet preserves completed independent reviews of the actual immutable
migration candidates. It is a static-review receipt, not a native Lean or final
publication acceptance certificate.

| Scope | Reviewed candidate | Result |
|---|---|---|
| Lean source bodies, public registrations, recursive registry, import closure | `59258099e2b06b4dd108304cfe27e1677454edf7` | 6,956 sources, 590 projects, 12,439 endpoint entries preserved; zero source-body, registry, or import failures |
| Historical research checkpoint relocation | `e3dc855d111019492afa9abbb9932864e971b941` | 67 package subtrees and 2,268 files retain exact blobs and modes |
| Documentation relocation and navigation | `83cfa58b00a04aa7ec7f8ee5ba186d817c191412` | 28 moves, 11 edits, 204 destination repairs; complete forward/inverse preservation and 1,394 inspected local links |
| Final nondecimal package reference delta | `64be753ced551f19db1fa17cafc643d169682f85` | 227 preservation checks; 20 file bindings and four original certificates preserved |

The documentation review composes the complete `d8504cfd` review with its exact
two-file `83cfa58b` descendant. The Lean review similarly composes the original
full source review with the exact final correction, then binds every final source
hash. Unchanged evidence is reused only where its source identities remain exact.

The nondecimal execution evidence from the earlier reviewed package identity is
retained separately in `../nondecimal-neutral-band/`. Final combined package
execution still requires the repaired source readers and exact integrated paths.

## Recorded limitations and failures

Original raw failure outputs remain in the packet. In particular, the earlier
whole-layer static runner reported unresolved reproduction references outside its
Lean/registry scope. Its source, registry, and import checks passed; the final
scoped receipt explicitly preserves the separate integration obligation.

The nondecimal delta review records the partial integration state: the old mirror
reader used its former directory depth and source paths, and a mapped report had
not yet been integrated. These observations do not establish final runtime
readiness. Live branch-consolidation receipts in the docs fragment are bound to
`cf974d4`; later main updates require a fresh live-record intake.

No old module proof receipt is presented as verification of a new module
identity. Native compilation, official kernel replay, executed axiom audits,
combined preservation/reference gates, and inspection of published `main` remain
separate acceptance requirements.

## Recovering the complete evidence

The archive is split only for reliable Git transport. `manifest.json` lists the
ordered parts, exact byte lengths, SHA-256 values, and Git blob identities.

```bash
python3 unpack_review.py --output /tmp/p196-independent-static-review
```

The unpacker verifies every part, the complete archive, and every inner payload
before extraction. `PACKET_MANIFEST.json` records all included files and the few
omitted duplicate expansions of immutable Git objects. Those expansions remain
recoverable from their exact commit and path; no unique review output is omitted.

The captured review scripts retain their original execution paths as historical
provenance. The reusable review CLI is
`migration_review_tools/review_migration.py`; the receipt-specific scripts and
their original commands are also included. The archived initial coverage review
is explicitly a cross-scope accounting of its listed inputs, not a claim that all
later result/reference repairs have already been composed.
