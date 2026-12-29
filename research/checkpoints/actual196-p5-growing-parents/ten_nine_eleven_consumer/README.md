# All-time exclusion of the complete [10,9,11] prefix on the 196 orbit

The checked endpoint `P196.Direct196Nongrowth.TenNineElevenPrefixExclusion.decimal196_all_time_no_ten_nine_eleven` excludes the mirrored digit-sum prefix [10,9,11] at every natural age of the decimal reverse-and-add orbit starting at 196. It retains the caller's supplied canonical decimal row and width. There are no fourth/fifth-column, incoming-growth, or lower-age premises.

These coefficients are sums of reflected pairs of decimal digits, not decimal digits of the orbit value. The theorem's exact type is

```lean
(t : Nat) (l : Nat → Nat) (L : Nat)
(hl : Canonical (orbit 196 t) l L) :
¬ Prefix (columnSum l L) L 10 9 11
```

## Public endpoints

All three endpoints are in `P196.Direct196Nongrowth.TenNineElevenPrefixExclusion`.

| Endpoint | Exact role |
|---|---|
| `canonical_ten_nine_eleven_parents` | For a positive seed and age at least 1, a supplied canonical current row with prefix [10,9,11] has the same supplied predecessor with prefix [5,4,15]. The result retains actual nongrowth, the common width, the complete column map, and low `001` / reflected `011` carries through index 3. |
| `numeric_after_six_no_ten_nine_eleven` | Excludes the whole [10,9,11] prefix at every age at least 6 for every positive integer seed. |
| `decimal196_all_time_no_ten_nine_eleven` | Excludes the whole prefix at every age for the literal seed 196. |

## Proof and accepted dependencies

The canonical parent theorem directly reuses `TenZeroNineThirdGrowingBound.numeric_ten_zero_nine_eleven_nongrowing`, which supplies actual nongrowth and the full transition map for the same adjacent canonical rows. The new `TenNineElevenFirstThreeInverse.raw_nongrowing_ten_nine_eleven_inverse` then forces the exact predecessor prefix [5,4,15] and all six correlated fringe carries. No five-column inverse table is required.

For an arbitrary positive seed at age at least 6, that predecessor has age at least 5, where the accepted `FirstThreePrefixExclusion.numeric_after_five_no_five_four_fifteen` theorem applies. For the literal196 orbit at any positive age, the predecessor is excluded by `P5AllTimePrefix196.decimal196_all_time_no_five_four_fifteen`, including predecessor age 0. The remaining current-age-zero case follows from the already accepted universal width bound and prefix symmetry. No numeric orbit or finite-prefix certificate is rerun.

`PROVIDER_INTAKE.json` records the exact previously accepted nongrowth source/object, the original acceptance at commit `14e65856bf592c993b731750f526904f4b134a28`, and agreement of the shared base definitions. Seventeen source/object provider pairs are held unchanged across the new executions. The earlier five-column O2 classifier is not imported by this consumer.

## Verification and preservation

The source `TenNineElevenPrefixExclusion.lean` is 4057 bytes, SHA256 `ad4d527c93d5074f9d1250b0939297a7963ec003aa3f5b30c9e9c67cb2901c1e`. The compiled object is 191352 bytes, SHA256 `500707f5627d40d6a3971b395cd36e853802527f6603e903981853c2e599508d`, Git blob `b77a6360d8e68c9652bbcd0f67c3293639b7cf12`.

| Stage | Receipt | Exit | Elapsed seconds |
|---|---|---:|---:|
| Compilation | `logs/compile_v1.result.json` | 0 | 1.1195163899974432 |
| Same-object kernel replay | `logs/replay_v1.result.json` | 0 | 0.7790687839878956 |
| Expanded imported audit | `logs/audit_v1.result.json` | 0 | 0.6671717730059754 |

The imported audit expands the complete canonical-parent contract and both exclusion contracts. Replay and audit preserve the compiled object identity, and all three stages preserve provider identities. `RESULT.json`, the original stage logs, and the transport directory preserve the verification and recovery evidence. This README records existing results without repeating any proof execution.

## Research significance

The result excludes every extension of the three-coefficient prefix [10,9,11] on the actual196 orbit, removing the fourth/fifth-column restrictions from the older O2 branch. Other first-hit alternatives require their own exclusions. P196 remains unresolved.
