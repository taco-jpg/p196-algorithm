# FirstSixteenReflectedRun R3: observed reflection-alias normalization

Status: SOURCE_REPAIR_NATIVE_PENDING. The repaired module has not been compiled or replayed.

## Original failure

The original compiler log cfb625fe1bb858d98ab650e8b5aedc4f8986c538 from run51929377824 records seven type mismatches at source lines227,236,257,301,314,354,366 and two omega diagnostics at the same source line289. The selected failed source was R2 62c2984d8c4d61eeb778cfbc5c53a340a26ba955.

The type errors show the reflection theorem's actualState expressions and the local s alias appearing in different syntactic forms. The mathematical reflection values are already present, but the restricted simp lists do not rewrite the mismatched port expressions.

The arithmetic log similarly treats the boundary score written as an explicit actualState lambda and the score written as upperScore (s (W 1)) as distinct atoms. The accepted boundary supplier already gives the exact bounds5 and7.

## Exact repair

There are eight literal replacement spans.

1. At the terminal H proof, explicitly change the three existing growth/low/high facts to fields of s k 6.
2. At terminal G, do the same for s k 7.
3. At terminal E, do the same for s k 9.
4. Give the already obtained lower and upper boundary-score facts explicit types 5≤upperScore (s (W 1)) and upperScore (s (W 1))≤7.
5. At the reflected P entry, change the existing reflection equality to the definitionally equal form using s (W 1-(v-1)) 1 and s (v-1) 1.
6. At each reflected upper nongrowing row, normalize the existing equality to s (W a-v) a and s v a.
7. At reflected F, normalize the existing equality to the s alias at v+1.
8. At reflected E, normalize the existing equality to the s alias at v+2.

All seven original simp proofs and their rewrite lists remain literal. All existing reflection indices, width calculations, source-port facts, and accepted theorem applications remain literal. The new change commands are definitional conversions only; they introduce no additional premise or arithmetic assertion.

## Preserved interface and result

The complete full12 public header and the full audit a970b984e918be1b88b999abe445fa809d48c8bb are unchanged. All three public predicate definitions are byte-identical. The theorem still returns the entire original UpperTrackedFirstSixteen witness first and the same reflected terminal/zero-entry/even-centre payload second.

The SAME witness k, original zero prefix, first Sixteen alternative, all current/next fit facts, centre exclusion, and earlier qualifying-entry implication are retained. No new source import, option, resource limit, endpoint, proof method, runtime validator, or native scope is added.

The two successful original prefix modules are not rebuilt or replayed by this source repair. Their original acceptance normalization belongs to the separate intake.

## Validation boundary

The packet includes the complete before/after source, exact eight forward and reverse replacements, the original compiler text, unchanged full12 audit, and the exact accepted FirstSixteenUpper boundary header. Source hashes, full literal inversion, public-interface preservation, and diagnostic coverage are checked statically.

Independent source review and the authorized singleton native retry remain necessary. No Lean, compiler, checker, validator, object/archive payload, or completed-job-log endpoint was executed or acquired during this repair.
