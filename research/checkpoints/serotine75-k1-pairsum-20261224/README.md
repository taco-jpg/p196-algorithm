# Original K1 sparse pairSum: verified Lean4 result

All3modules 和22 imported endpoint checks passed actual run51660737673/job159689060004 at20782650bc086abb550f15dcb552bfab73c1f737. Canonical main activation remains pending. P196 remains unresolved.

The verified `pairSum_spec` states `has (pairSum a z) k ↔ ∃x y,has a x ∧ has z y ∧ k=x+y`. The literal UInt64 loop satisfies the same exact contract under `2≤b≤32` 和 both input masks below `2^b`; output is below `2^(2*b-1)`. Accumulator correspondence holds for every UInt64 accumulator. The original CTZ/clear/shift/OR algorithm is preserved. No physical-correlation, full-window, DFS-exhaustion, C++ compiler/ABI, or196-orbit theorem is inferred.

Original C++ blob:e84723cbd3d0d0c4321701227a2d623895af86e6. Researcher4's paper argument 和 researcher7's accepted normalization are reused.

Exact sources: `verified-sources/`. Complete original artifact17799041000: `verified/run51660737673/`,12base64parts,1721751bytes/SHA256 c579f772a87025108712e8c3de418188fbcf1513395454bf6ef241204c7726ac. Original compiler/replay/imported-audit receipts 和 raw logs retain all30 artifact members, accepted source/object identities, 和 nested prior attempts. All new successful stages exited0. Earlier accepted dependencies were never recompiled/replayed. All22 axioms are subsets of propext/Classical.choice/Quot.sound; no Mathlib or admitted proof.

`attempts/` preserves all failures 和 statement-preserving repairs. Draft-only source comments describe initial preparation; later exact receipts establish acceptance. `integration/` provides the canonical registry 和 source-reviewed typed audit for owner28; catalog/preservation/main gates remain separate. `composition-dependencies/` preserves original normalization inputs, including Norm's historical omitted warningAsError qualification. The local normalization composition is the next separate target.
