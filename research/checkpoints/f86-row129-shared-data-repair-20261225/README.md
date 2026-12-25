# Row129 shared data representation repair

Status: SOURCE_ONLY_UNCOMPILED. P196 remains unresolved.

The original run 51718370369 failed with a stack overflow in ReadBindings and accepted none of its seven selected modules. The preserved log does not locate an individual declaration.

Phase129.entries, Phase130.entries, and periodEntries now use the same existing ReadData trees through toList.toArray. Complete recursive expansion of the stored tree structure, including every join's declared left/right lengths, was compared against each original literal array: all 14,964 pairs and their order match. The three public array names and types remain. This is an explicitly changed representation, not a source-byte-identity claim.

ReadBindings preserves its public binding/size/read/lookup statements. The six representation/size proofs use the stock List projection theorems and the generic ReadTree.length_toList theorem. The observed unnecessary-simpa warning is repaired in that generic theorem. ReadData only receives a corrected comment; its complete executable declaration suffix is unchanged. Pilot129 is byte-identical, including the original checker, certificate, bounds, witnesses, and final row129 equation.

All original sources and actual failure receipts are preserved. No compiler, checker, resource limit, runtime flag, acceptance policy, old object, or ledger is changed. All seven modules must still pass fresh build and original official kernel replay, followed by the original registered endpoint audit. No new native execution or proof acceptance is asserted here.
