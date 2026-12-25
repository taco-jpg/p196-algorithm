# Public interface to the accepted seven-column walk

Status: complete excluded Lean source, UNCOMPILED. No workflow, ref, or native job is created.

The public `walk_contains_numeric` is a direct term alias of the accepted private theorem from source60f / acceptancecd668. Its entire typed binder/result text is byte-identical to the original. No induction or original walk proof is repeated.

## Exact private-name reuse

Lean4.19's official `Lean.mkPrivateNameCore` constructs a private constant name from the exact main-module name and exact original user name. Its numeric private component is determined by that official function. The source therefore does not guess a printed or mangled name.

Two local syntax macros produce only `Lean.mkIdent` syntax using that constructor: one for the accepted walk theorem and one for its accepted initial-extension fact. Their outputs are used as ordinary theorem terms with explicit complete types. They perform no environment read or mutation and have no proof-search or fallback path. Exact environment-name lookup and subsequent type checking fail if the original constant is absent or its type differs.

The unchanged source guard bans custom term elaborators; none are added. These are ordinary local syntax macros, not a guard exception. Official pinned API files and Git blobs are recorded in `api_sources.json`.

## Generic terminal theorem

`numeric_terminal_membership` has precisely the requested data:

- A nonempty list of complete six-coordinate prefixes.
- One family of actual canonical rows at `orbit n (t+i)`.
- The same digit functions `d i` and widths `W i` throughout.
- Width at least seven at every listed row.
- The exact six-coordinate prefix at each index.

It concludes that the actual seven-coordinate prefix of the last row belongs to the existing `FixedIncomingSevenLiftCuts.lifted ps`. It adds no positivity or age premise. The proof only separates the first prefix from the tail, reuses the accepted initial-extension fact, and applies the accepted walk alias. The final index is exactly `ps.length - 1`.

No finite terminal table is repeated here. The root's separate finite consumer can use this public interface directly.

The imported audit contains two full intended types; all physical `wordPrefix` expressions are expanded into their six/seven actual column sums. Ordinary compilation, same-object official replay, and the full-type/axiom audit remain pending.
