# Audit scope correction

Current source/audit commit: `a87b2dac7fb5a76578b00ad4d8c4eab2a7675894`.

The source remains byte-for-byte unchanged. The imported audit adds exactly the namespace opening and `autoImplicit false` / `Elab.async false` options. Its full public type, nine caller arguments and direct theorem application are unchanged.

Root identified the missing imported-audit namespace scope before the selected FIVE core `9093f9df732218b877df58b87b0ce38856af7d6f` was activated. That core is blocked. Earlier source/API reviews and author checks remain historical evidence; they did not establish Lean parsing of the old audit.

Current exact repair evidence is in `audit-scope-repair/`, including complete inputs, the executed static checker, full before/after inverses and source readbacks. `API_BINDINGS.json` and `SOURCE_STATUS.json` bind the new actual revision. Inherited original checkers, inputs and `PUBLICATION_READBACK.json` describe the historical packet. The new repair final receipt is `audit-scope-repair/PUBLICATION_READBACK.json`.

No Lean, native, accepted-proof replay, scalar census, binary, original endpoint, intake or ref action occurred. Current genuine review and native acceptance remain pending.
