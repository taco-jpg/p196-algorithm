# Exact isolated cloud continuation

This commit replaces the retired reduced-Z3 workflow with the controlled retained-frontier continuation. The source is prepared for one push-triggered gate; a source commit alone does not certify execution or current liveness.

Final run-cloud.py SHA256 ae4b1444948284162273a14ae038f5e393c5735a6a51d1741314d14396ad13b7 (13328 bytes) passed Python AST parsing. The generation1 checker20875899 and preparationf994018d remain unchanged. Route's reviewed worker a541776/27e6cad1 is reconciled by three small transport changes: retain two extra control receipts remotely, retain publisher stdout/stderr/result on success/failure/timeout, and guard artifact paths until runtime creation succeeds. Mathematical input and solver calls are unchanged.

Publisher/controls are copied byte-exactly from055855c4: Git blobs a84bcb833b847b61d24d7410f2dd84678635265c and6887564c9e49a844e3225ed020045c5da83750e5. No bare-remote controls or new-prefix RUP replay has run before this activation. Both are mandatory workflow prerequisites; actual receipts decide their status.

The workflow preserves exact input reconstruction, installed-backend controls, complete RUP replay, one native instance across slices, immutable hash-bound Git checkpoints while the process lives, a100MB raw-proof pause, explicit storage/wall limits, timer joins and complete final snapshots. Native state is process-local. Source checkout remains separate from runtime and checkpoint worktree. The dedicated progress ref must be absent for the first claim, and every subsequent publication uses its prior returned exact head.

All clauses still represent the original remaining W23 region plus checked learned consequences. No optional charge/fourth-column/profile cuts are included. A concrete SAT assignment must pass original finite-table decoding and literal Lean capsB acceptance, then the established AssemblySafety endpoint. No candidate, new Lean theorem, full-domain UNSAT or P196 verdict is claimed by this infrastructure.
