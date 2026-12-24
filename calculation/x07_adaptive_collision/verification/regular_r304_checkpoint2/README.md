# Actual regular r304,h489 fixed-table scale obstruction

This checkpoint contains 30 complete Lean modules and 49 registered public endpoints. All 30 modules compiled with Lean 4.19.0 under the existing 8 GiB / 1200 second limits. The coherent repository kernel-replay/axiom gate remains pending.

The final endpoint is `X07AdaptiveZeros.CoupledRegularR304.fixed_tables_actual_regular_scale_lower_bound`. It uses the existing `CoupledRegularStepBarrier.ActualRegularLiveBudget (3*K) allowance (scaledClockPotential K)` and `allowance + 2 = 7*K`, and proves `44 <= K`. The budget domain is unchanged: all actual regular-family live-gap steps. No pre-first-palindrome restriction is added or inferred.

The witness is the recorded r304 trajectory from phase16, through h490. Twenty-five disjoint bounded certificates cover exactly the 490 ordinary reverse-add transitions and numerical carry-cut gap transitions. Transport identifies each recorded number with the same ordinary orbit, fixes the canonical width through decimal-width uniqueness, and uses the exact actual global/left/right carries from NumericCarryCuts. Complete source and successor digit words identify the terminal paired columns.

At h489 the width is 821, the next width is 822, and the tracked gap changes from (256,258) to (257,258). The old fixed-table potential is 2*K+85 and the next is 8*K+168. The actual budget gives 87 <= 2*K, hence 44 <= K. This is a necessary bound for these unchanged tables; it does not show K44 sufficiency or resolve P196.

## Verification evidence

- Chunks 0 through 4 have original successful compilation, fresh official checker replay, and separate exact endpoint audits.
- Chunk5 compiled, then its standalone replay was interrupted when the parent requested compilation-only work. Its original incomplete receipt is preserved unchanged, with a separate interruption note. No replay acceptance is inferred.
- The other 24 modules have compilation-only receipts. The root will run one coherent acceptance gate for the whole candidate.
- Barrier attempt1 failed only because a rewritten reflexive bound 821 <= 821 was not closed. Attempt2 adds `Nat.le_refl 821`; no statement changed. The failed source and original failed receipt remain in the archive.
- No native replay-ledger entries were created, modified, or synthesized.

The archive `regular_r304_local_evidence.zip` preserves all 30 exact sources and objects, every local original receipt/log/dependency snapshot, the failed attempt, the unmodified verifier harness, and a per-member SHA256 manifest. Its SHA256 is 8708639bf02f60ead1976c03cc33884da703e4cd4a61ea1add87d89942a55819 (2493559 bytes). Existing accepted129 dependencies are bounded by their immutable original artifact and recovery receipt rather than rebuilt or duplicated. The exact NumericCarryCuts and r20 dependency sources, objects, and original acceptance receipts are retained in parent checkpoint 5f293741f344d35b0d46ab90bd278cdbbf8ccb64.

Independent semantic review passed against final Barrier2211969d, Transportfa2c7738, TraceAssembly67ead7a9, Data033ad74b and PointDataa455a9bf. That review does not replace the pending coherent kernel gate.
