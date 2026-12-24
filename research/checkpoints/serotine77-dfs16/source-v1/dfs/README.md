# K1 DFS completeness source packet

**Status: SOURCE_ONLY. Zero new Lean compilations, official replays or imported audits.**

This packet supplies a complete Lean proof attempt for one missing obligation after full-window retention: a represented concrete continuation follows a legal branch all the way through the original finite-prefix DFS. It is outside researcher75's frozen Nat12 gate 和 manager88's word40 gate.

## Source contract

Original C++: `calculation/decimal_frontier/lattice_formats/agent4_mask_soundness/kinkdfs_mask.cpp`, blob `e84723cbd3d0d0c4321701227a2d623895af86e6`, SHA-256 `289455f35f689c4f4eb331f987ae4fba51816c973ca5cd63e67ca2d95122ef76`.

| C++ behavior | Lean representation |
|---|---|
| Each digit 0 through 2b-2 is tested once | `sumBelow (2 * E.base - 1)` |
| Last assigned free digit skips odd values when initial length is odd | `choiceAllowed` |
| Store one selected digit, leave the rest of the array unchanged | `putDigit` |
| Recurse only after that extended prefix passes feasible | `dfsLeaves` |
| Stop when assigned == w | Zero remaining depth, with assigned + remaining = freeWidth |
| Check the initial provided prefix even if already full | `searchLeaves` |
| Increment unsigned 64-bit leaves counter | `dfsLeaves64` / `searchLeaves64`, unsigned modular additions |

The recursion is structurally finite. Its fuel is initialized to `freeWidth - assigned`; the completeness theorem supplies `assigned ≤ freeWidth` through the original `PrefixFits` contract. The predicate `assigned + 1 = freeWidth` is the original last-index condition on these legal recursive calls.

C++ leaves later digits overwritten after a recursive child returns. The functional model does not silently assume suffix restoration: `feasible_eq_of_prefixEq` proves that feasibility reads only the assigned prefix, 和 `dfsLeaves_eq_of_prefixEq` propagates that fact through the recursive count.

This is an explicit mathematical model of the control logic. No formal C++ compiler/interpreter simulation is claimed.

## Main intended implications

`searchLeaves_lower_of_concrete` reuses `feasible_of_concrete_continuation` for every fitting partial prefix. It retains all original future `FrameLegal`, `ConcreteStep`, initial prefix, lattice, carry, growth 和 centre hypotheses. It does not assume a DFS result, an accepted leaf or mask inclusion. It concludes a natural-number count of at least one.

`searchLeaves_le_power` bounds the number of leaves by

\[
(2b-1)^{w-a},
\]

where a is the initial assigned-prefix length. This yields a sufficient no-wrap criterion only when that bound is below `UInt64.size = 2^64`. No claim is made that this criterion holds for every width.

`searchLeaves64_toNat` retains the exact modular value:

\[
\text{word count} = \text{natural count} \bmod 2^{64}.
\]

Consequently `zero_report_excludes_concrete` requires an explicit no-wrap bound before a zero unsigned count excludes the represented concrete continuation class. It does not assert that any historical result actually overflowed.

A positive leaf remains only an abstract mask survivor. The source never identifies such a leaf with a concrete trajectory.

## Files 和 proposed verification

- `DFS.lean.txt`: install as `P196/K1WindowRetention/DFS.lean`.
- `ImportedAudit.lean.txt`: 16 full intended type checks 和 16 corresponding axiom queries. The type contracts were copied from the source headers, not inferred from a compiled artifact.
- `SOURCE_BINDING.json`: exact source/audit hashes, all endpoint types, frozen Nat prerequisites 和 remaining obligations.

The minimal non-Init dependency is the existing Nat horizon chain. Frozen pins: Scans `49968977…`, Step `ac81970a…`, Horizon `2d1e6939…`; the full values are in the binding file. Norm/ClearBit/PairSum are inherited old dependencies. Bounds/Word64/PairSumWord64 和 the new word40 layer are not imported.

Only after genuine Nat12 acceptance should a single assigned verifier compile this new module, repair actual diagnostics without changing its statements, replay the exact object with the official checker, 和 execute all 16 imported type/axiom audits. No new executor or verification route was activated here.

## Remaining boundaries

The current control functions use the Nat feasibility model. Future correspondence to literal C++ mask decisions must use the separate whole-window word-equivalence result for every legal tested prefix. The recurrence of the unsigned tally is explicit; a formal operational simulation of C++ mutable execution remains outside this module.

Actual run completion, resource exhaustion, signed arithmetic, array safety, table/constructor instantiation, the intended offset range, prefix-partition coverage 和 future periodic-lattice realization remain separate obligations. An ordinary196 trajectory still needs the independently assigned physical extraction 和 all required lattice premises. No all-time original196 conclusion follows here.

## Duplication search 和 storage history

The bounded source search found `P196/Drafts/Agent3PrefixContraction/BinaryBlockCounts.lean`, which counts surviving binary-automaton words. Its alphabet, transition state 和 acceptance relation differ from the literal K1 variable-radix/prefix-feasible recursion, so no equivalent theorem was identified in the searched tree. This is a scoped search result, not a global repository absence proof.

The initial write failed with ENOSPC before the target directory existed. A subsequent executor recovery cleared the previous workspace. The complete source was then retained in four `functions.store` chunks, written successfully to the original workspace path, 和 hashed. These actual source files are now ready for manager88's same Library checkpoint. No failed write is represented as saved work.
