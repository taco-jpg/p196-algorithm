# PhysicalFourVisibleReturnCore: terminal-inclusive corollary

## Status 和 dependency

UNCOMPILED source-only corollary with one public endpoint:
`UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore.fields_four_visible_return_in_saved_core`.

Its sole direct import is the unchanged pending `PhysicalThreeVisibleReturnCore`, source4756B/SHA256 `21c2bf48a3e3e067e743f7494415322f02eea6a518f4fa2d7dd6102accca755b`, durable in checkpoint `9674b52d68aed0403f6be5678c656a759707580b`. The source was read 和 hash-verified before this draft 和 verified unchanged after writing it.

No previous physical or visible-cycle source, controller, gate, ref, or workflow is modified. No native process or accepted-proof rerun occurs.

## Exact additional hypothesis 和 conclusion

Every premise of the three-visible-return physical theorem is retained unchanged: original `Fields.Laws E M T`, arbitrary absolute start 和 clock rotation, positive N with6∣N, start+N≤T, K+5<M, source origin+1 和 two uniform columns only for j<N, the weaker terminal origin margin, one terminal uniform column, 和 the three actual coefficient returns.

The sole new premise is the actual fourth observed return:

```lean
Fields.inlet E (start+N) K = Fields.inlet E start K
```

The conclusion changes from all original j<N to all j≤N. Its vertex remains exactly:

```lean
normalizeVertex rotation
  ⟨Fields.column E (start+j) K,
   Fields.column E (start+j) (K+1),
   Fields.column E (start+j) (K+2),
   Fields.inlet E (start+j) K⟩
```

This inlet at K is the observed fourth coordinate. It is not the hidden coefficient at K-1 or its preceding inlet. Neither hidden field is required to return.

## Proof

For j<N, apply the existing physical three-return theorem directly; no extraction, normalization, periodization, or saved-core proof is repeated.

For the only remaining case j=N, positive N allows its already supplied j=0 membership result. The three coefficient returns 和 the added actual inlet return identify the complete observed terminal vertex with the initial observed vertex.

Accepted `PeriodicSegment.phase_preserved`, applied with offset start+clockOffset rotation, lengthN, phase period6, 和 timeN, gives the normalized phase equality at start+N 和 start. The proof uses 6∣N 和 Nat.mod_self, then transports the j=0 result through that phase equality 和 the four observation equalities.

The exact accepted PeriodicSegment source is f1e3bc7bebc94162b1247e300e7e6a44033ba303a5fd6985316abc59c3ca6369 / Git blob84977fd8fe311664a97910b4e79fe31e5c3e9c12. It is already a transitive dependency of the imported physical consumer.

## Terminal boundary

There is no extra edge at start+N, no source validity at that row, no terminal Step, 和 no law beyond start+N. The result allows start+N=T. Terminal membership follows solely from equality with an existing original source vertex; it does not upgrade the terminal physical row to a source witness.

In particular, the earlier need to distinguish original t<N from a patched symbolic endpoint is respected: actual membership at the terminal row is obtained only after all four actual observations are assumed to return.

The statement is a conditional finite-window result. It does not assert that such returns occur for an original P196 candidate, construct a physical periodic extension, or resolve P196.

## Reuse 和 audit

The old Closed12 result is not imported or reproved. This corollary composes the unchanged general physical three-return theorem with exact observed equality 和 accepted phase preservation.

The full imported audit repeats every premise, the added inlet return, 和 the all-j≤N conclusion, applies the sole public endpoint, 和 requests its axioms. One public axiom print also appears in the source. Independent static review is requested; strict compilation, emitted-object replay, 和 imported type/axiom acceptance remain unrun.
