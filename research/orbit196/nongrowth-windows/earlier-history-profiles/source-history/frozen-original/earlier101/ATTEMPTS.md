# Earlier101 verification history

All failed attempts are preserved. No failed theorem was admitted.

- Compile01: scalar proof succeeded; physical body had local-let simplification mismatches and redundant decide after closed numeral simplification. Exact source attempts/01.lean and logs/01_compile.* remain.
- Compile02: local carry hypotheses aligned to the SAME named rows and redundant tactics removed. Entire physical source passed, then stayed unchanged.
- Replay03: module lookup failed before kernel replay because the first LEAN_PATH root shadowed the local P196 namespace. No proof rejection occurred. The original failure is retained.
- Replay04: local module root first, with unchanged accepted Foundation object available under its expected namespace. Official replay passed on the identical physical object.
- Canonical05: width normal form failed to simplify folded local lets. Exact source attempts/canonical01.lean remains.
- Canonical06: explicit carry equalities at the expanded SAME row expressions made the iterPairs width/map identity simplify. Whole canonical source passed.
- Canonical07: official replay passed on the identical canonical object. The accepted physical module was not recompiled or replayed.
- Audit08: unsupported printer option pp.width was the only error; retained attempts/audit01.lean and log contain the complete contracts.
- Audit09: removed that printer option only. Both complete imported contracts and all public axiom checks passed. Theorems depend only on propext and Quot.sound; SecondProfile has no axioms.

No accepted dependency was rebuilt or replayed. Absolute local Foundation symlinks are environment configuration, not published proof artifacts. The publication reproduction instructions must restore the already accepted source/object pair to one coherent P196 module root.
