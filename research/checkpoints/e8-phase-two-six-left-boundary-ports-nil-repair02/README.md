# LEFT nil-case repair02

The saved Boundary03 strict-build-1 diagnostic contains exactly two `rfl` failures in the nil branches of `low_append_cut` and `high_append_cut`. The full 1,737-byte stage diagnostic matches the digest and byte length recorded in the already consumed original job log. No original endpoint was requested for this repair.

The repair replaces only those two branches with explicit `simp only` normalization. The low branch uses `List.nil_append`, `List.length_nil`, `Nat.zero_add`, `lowAt`, and `exitCarry`. The high branch uses the first three rewrites. All 27 declaration headers, all five complete public declarations, both cons branches, imports, options, and all other source bytes remain exact. The source grows by 128 bytes.

The two accepted foundational definitions are copied in the complete API: `lowAt Q li j = exitCarry (Q.take j) li`, and `exitCarry [] li = li`. The low nil equality therefore has the same normalized expression on both sides. The high nil equality becomes reflexive after index normalization. The repair adds no premise and changes no mathematical algorithm.

The author static checks cover the exact forward/reverse source transform, complete declaration/API preservation, the 100 complete original dependency records, 38 supplier spans, 12 full accepted supplier sources, and the saved diagnostic. The repaired source is UNCOMPILED. The failed original printed `sorryAx` for two dependent public endpoints, so no LEFT acceptance is inferred. Root retains compiler/native execution, original acquisition, and acceptance authority.

This additive checkpoint preserves the old source and records the intended canonical installation path. It changes no branch reference or main-tree file. Repository Git custody is used for this existing synced project; no duplicate Library Page queue is created.
