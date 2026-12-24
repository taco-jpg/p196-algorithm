# Physical width4 syntax repair with accepted Scalar reuse

Original actual run: [51677767843](https://github.com/taco-jpg/p196-algorithm/actions/runs/51677767843), job159745434052; permanent publication [380647b9ea64119bc02b0b05fa365f00aeb8fc50](https://github.com/taco-jpg/p196-algorithm/commit/380647b9ea64119bc02b0b05fa365f00aeb8fc50). All metadata gates passed.

## Established Scalar theorem

The source1744B/SHA256 `fc6586b0a75efa2fa47c0e666d6a15252f1682c02c7774bb4c73e8b7b679b77c` produced the genuine577624B object SHA256 `02c3775860c2c024ccdce2ce2d199db57e8af324a9e4706566adb95346cd35c9`. Strict compilation took1.767925373 seconds, official same-object replay1.117023140 seconds, expanded imported signature/axiom audit0.214385314 seconds; all exited0. The theorem fourth_projection depends only on propext 和 Quot.sound.

This is actual module-level acceptance inside an honestly failed two-module run. The aggregate offline-verification status remains failed because Physical did not compile. No aggregate success receipt is invented.

## Actual Physical failure 和 same-statement repair

Physical line153 reported unknown tactic at by_contra; subsequent unsolved goals followed that syntax failure. The only proof change replaces the local width4 argument with:

```lean
    have hL4 : 4 ≤ L := by
      by_cases hgood : 4 ≤ L
      · exact hgood
      · have hwidth : L = 3 := by omega
        have hsym := hU.2.2.2.1 0 (by omega)
        have hoverlap : U 0 = U 2 := by simpa only [hwidth] using hsym
        omega
```

All public hypotheses, conclusions, physical-column helpers 和 expanded imported audit remain unchanged. The repair uses the existing by_cases tactic already exercised by the accepted Scalar proof. It remains uncompiled until the reviewed remaining-module gate executes.

## Exact reuse boundary

The original actual capsule is21557726B, SHA256 `930ebd545beae44a09c872e63c6d33c2e6c56907ac3ffe2c37fee788ae893741`, Git blob `663f22570b70094b0124a6defba454b94c228525`, with311 original payload records. Its original manifest SHA256 is `e18ed0e608be980cd391536103ec393d57cead5f0b3a22dfe8f832313361af58`. The retry authenticates every member, the actual Scalar result row 和 all three original stage receipts/logs, the original clean pinned checker identity, the original expanded audit bytes 和 the unchanged ledger before restoring Scalar's bare object. No failed Physical product is reused. Scalar has zero new builds, replays 和 audits. Only the remaining Physical endpoint is a fresh native target.

Original first failure d63e1221afdcb468a11531986669e93fc7fc5f46 和 both source versions remain in ancestry. P196 is unresolved.
