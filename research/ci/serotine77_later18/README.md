# Original P196 18-endpoint resume gate

This packet resumes run 51665626824 at original candidate b4e6ed3611e772bb596dcff927ba6eced946a6f2. StationaryFourthTerminalBridge strict compilation and official replay both passed. Its imported audit failed under warningAsError because proof binders were unused. TerminalCore and SavedCore did not start. The original failed status, receipts, and raw logs remain unchanged under resume_inputs.

The exact first object is SHA256 7f767f73ad0079200e7c78cc128f2f7f61e1db45eb48aa3c8d5672a695ab63fe,246840 bytes. The controller validates the original run/candidate, source, object, compiler/checker, commands, limits, primary receipt, stage receipts, and raw logs before reusing those two successful stages. Original control files establish the exact 391 accepted import records. The transport is decoded without compiling or replaying this object again.

Root repaired only 41 unused proof-binder names in the three audit files, adding underscores. Runtime inverse substitution must reproduce the original audit hashes. All mathematical source files and complete endpoint types remain unchanged. warningAsError stays enabled.

Target0 executes only the repaired imported complete-type/axiom audit. Its current receipt actions contains that one new stage; reused_actions identifies the two original stages. The original failed audit remains failed. Only a successful new audit promotes the exact object into the verified prefix. Target1 and target2 then run their original strict compile, same-object official replay, and imported type/axiom gates. Total new proof-native stages:7. Counts remain10/4/4 endpoints; accepted import count remains391.

All accepted bytes and every available new object are rehashed between stages. All accepted modules are copy-only, with no accepted native reruns or re-encoding. The first failure stops execution and preserves earlier success. Limits remain4GiB,oneCPU/thread,64MiB stack,1200seconds CPU/wall per stage. Runtime pins and bounded helper are unchanged.

CLI remains controller.py prepare/runtime/verify with --out and --manifest-sha; runtime also receives --toolchain,--checker-root,--archive. Root owns the workflow, publication, and activation of the existing finite branch. No local Lean/checker execution is authorized or performed by this worker. This packet does not itself establish new Lean acceptance or resolve P196.
