# Conditional complete-row cut analysis

This source-only addendum reuses exactly the saved complete outgoing rows. It makes no new transition query. The original graph-only certificate remains unchanged.

The extra physical premise is essential: FullColumns supplies a literal next column at every actual index below a row's width, including its folded centre. With root width at least 47, nondecreasing participating widths and cuts at most 23, all current no-next-column rules apply to the SAME complete rows. Pair traps additionally use the corresponding carry meeting. No arbitrary abstract centre state is rejected on those grounds alone.

`analyze.mjs` consumes the original complete-cache entries and exact guarded seeds preserved with commit 05b90374. `proof_updates.json` replaces matching original proof records by state string and appends new records. The unchanged records remain in that original certificate. Node chunks and `index.json` retain every new guarded edge, seed and open endpoint. `verify.mjs` independently checks each original saved edge witness, every backward record and every retained/rejected node against the new scope. It was executed in the functions JavaScript runtime; no Lean/native run occurred.

The new four-row rule uses source 8400f57b at commit 31eab755. The rank-zero local cases require an actual full-word next column. Positive ranks require sufficient remaining inspected cuts. Unknown outgoing rows remain open. Neither b0 seed family closes.
