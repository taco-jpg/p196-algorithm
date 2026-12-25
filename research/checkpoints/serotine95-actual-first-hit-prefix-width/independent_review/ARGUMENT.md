# Actual first-hit low-prefix width: independent review

Status: SOURCE_API_PASS_NATIVE_PENDING.

Reviewed source: `25f831f026a9323d17ca46a63e12699183c1f4ab`. Endpoint: `P196.Actual196NongrowthAdjacency.OuterElevenNineActualFirstHitPrefixWidth.actual_first_hit_nine_step_low_prefix_width`.

The pending start-high provider returns an actual coefficient index `i < L` with `10 ≤ s i`. Accepted folded-column symmetry gives `s i = s (L - 1 - i)`, using the supplied finite representation at both in-width indices. The low-prefix premise excludes both indices from `[0,m)`. Therefore `m ≤ i` 和 `m ≤ L - 1 - i`. Their sum is `L - 1`, yielding `2*m + 1 ≤ L`.

This argument uses the same canonical row at `t - 9` throughout. It adds no clock, terminal-row or history-width assumption. It remains valid for `m = 0`; the high witness already forces `L > 0`. The theorem does not assume a palindrome at `t + 1`.

The original unrun `9e0fc73f7ebcc3fc52944d65f1231560936f57e3` source used two `by_contra` sites in a Std-only import closure. The owner corrected only those sites with explicit `by_cases`. Both complete source reconstructions passed; the 297-byte raw public type 和 814-byte audit are unchanged. This is a source review correction, not an observed native failure of that module.

38 executed byte/type/API checks 和 13 mathematical/API findings passed. No blocker remains. Foundation acceptance is reused; the provider 和 this separate new source remain native pending. No frozen first-hit cohort was changed.
