# Rejected strengthening: witness carries are not all forced

The initial finite diagnostic deduplicates by(root,prefix). Its stored all-zero continuation carries are representative witnesses, not proofs of unique carry assignments. The proposed c1=c2=c3=0 consequence is FALSE and was rejected before any compiler or solver activation.

The exact arithmetic retains c2=0 and (y,c0)=(10,0) or(14,1). It leaves c1 and c3 independently free. For example fourPrefixB(80*k)10 0 1 0 1=true gives the same prefixes as carries0000. The complete corrected Lean endpoint two_relaxed_witnesses checks both y branches for every a,b:Fin2. No c1/c3 zero unit clause may be generated from the representative witness.

The rejected uncompiled source is preserved as rejected-fullcarry.lean.txt; it is excluded from the verified source tree. The canonical corrected source and its actual gate decide the accepted boundary.

Current canonical correspondence: [OuterSecond53Finite.lean](../../../lean/P196/W20ScalarT240/OuterSecond53Finite.lean) registers `two_relaxed_witnesses`, `trace_domain_four_edges` and `middle_prefixes_four_edges`; the [actual consumer](../../../lean/P196/W20ScalarT240/OuterSecond53.lean) registers `caps_second_trace` and its second-domain projection. The [rejected snapshot](rejected-fullcarry.lean.txt) remains unchanged. Its false uniqueness strengthening is not a task to formalize; the unrestricted-inlet witnesses refute it for the finite relaxation. They do not assert that every independent inlet choice extends to an original complete cap. Verification history is in the [checkpoint](CHECKPOINT.md).
