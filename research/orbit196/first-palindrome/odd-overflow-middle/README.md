> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/odd-overflow-middle/README.md).

# Odd middle before a decimal overflow hit

**Five endpoints checked. P196 remains open.** These isolated proof sources and receipts are outside the active build. A draft PR allows review of the proof and its exact providers before integration.

## Both earlier widths

[OddProfile.joint_middle](P196/Direct196Overflow/OddProfile.lean.txt) takes the complete CarryPartition.Profile q d (2*j+1), j ≥ 2, and an admissible earlier r of width R. The actual next width and every active successor coefficient must match q. Here d is the digit row from which the next addition overflows into a palindrome. The width of q equals the width of d. No particular outer A or B prefix is required.

Let (u,v) be q at (j−1,j), and a,b,c,e the four consecutive earlier carries of r starting at j−1. The only (u,v) pairs are (0,0), (5,0), (5,10). The tables unpack the two predicates in the theorem using those binary carry values. They give a necessary cover. Individual local alternatives need not have full antecedents on the actual orbit.

| Odd R = 2j+1, no growth | r(j−1) | r(j) | abce |
|---|---|---|---|
| (0,0) | 0 | 0 | 0000 |
| (5,0) | 2 | 0 | 1000 |
| (5,0) | 2 | 10 | 0010 |
| (5,10) | 12 | 4 | 1101 |
| (5,10) | 12 | 14 | 0111 |

| Even R = 2j, growth | r(j−2) | r(j−1) = r(j) | abce |
|---|---|---|---|
| (0,0) | 0 | 0 | 0000 |
| (0,0) | 9 | 9 | 1111 |
| (5,0) | 5 | 0 | 0000 |
| (5,0) | 14 | 0 | 1001 |
| (5,0) | 14 | 9 | 1111 |
| (5,10) | 0 | 5 | 0000 |
| (5,10) | 0 | 14 | 0110 |
| (5,10) | 9 | 14 | 1111 |

The proof uses the actual central port from BinaryCore.profile_encodes and the neighboring port constraint of CarryPartition.column. For odd input it combines the nongrowing equation, parity of the earlier center and both output bounds. Growth uses two shifted interior equations and the preceding column bound. This last bound ties a to r(j−2).

[Attempt 04](logs/OddProfile-04) passed strict compilation in 62.238507 s, official same-object kernel replay in 43.25249 s and the [full imported audit](OddProfileAudit.lean.txt) in 14.954948 s. Endpoint axioms are propext, Classical.choice and Quot.sound. The source SHA-256 is `93833f955effc6944c7ed623b8f3b10399a071965d37c308ac8abb6c9a9c612f`. The object SHA-256 is `78ca1f647658b42f3a6b7ca62150d1cfc47a57c394d34dc8937a6b266a804e11`. The xz blob is `fba1a1e00e4964846bdb2bf062afce24504abe8c`.

All earlier failures are retained in logs. Attempt 01 saw a split import root. Attempt 02 lacked the preceding-column bounds and index normalization. Attempt 03 incorporated the newly published BinaryCode object and fixed the arithmetic, leaving a warning-as-error on an unused bound. Only the unused binder name changed for 04.

## Verification inputs and method

- Original main [24312e30](https://github.com/taco-jpg/p196-algorithm/commit/24312e308a8bac32b6d3105f1531c98e688690c3) supplies P196.Foundations.LychrelDigitSums and P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction. The latter is a roster check for the numeric attachment and is not imported by joint_middle. Original foundation object Git blob 63f80c5d3211e3835241337b7622593246519fb3.
- [CarryPartition and StrideCounts](https://github.com/taco-jpg/p196-algorithm/tree/6f1f09910515d74116577088beb8ae2c4bbd231b/research/checkpoints/direct196-global-overflow-carry/P196/Direct196Overflow) and [CanonicalGap](https://github.com/taco-jpg/p196-algorithm/tree/87a23d2c7ad99e94b36859b6b467bb1bcbb070e1/research/checkpoints/direct196-global-overflow-carry/P196/Direct196Overflow) are the frozen PR511 objects.
- [BinaryCode](https://github.com/taco-jpg/p196-algorithm/tree/6841863081ef26ca2a00bcbd75fe730a79d83881/research/checkpoints/direct196-overflow-binary-code/P196/Direct196Overflow) is the original PR521 object.
- Lean 4.19.0 and official lean4checker at e11f65c651edd58d68ba260015d2bfde5102cd7f. The [driver](verify.py) checks tool and object SHA-256. No provider recompile or replay occurred.

For reproduction, use an isolated directory with the source and audit restored by removing the final .txt suffix. Put the exact provider objects under P196 at their module paths and link imports/P196 to that same P196. Set P196_LEAN and P196_CHECKER to the exact binaries. Run `python3 verify.py OddProfile` with an empty local logs directory and no existing target object. The archived object is for downstream reuse. The three JSON receipts record the exact commands, elapsed times, return codes and file hashes. Empty compiler and replay logs indicate no emitted text, and the audit log contains the endpoint axiom output.

## Checked older-edge restriction

[OddProfile.older_nongrowing_cut](P196/Direct196Overflow/OddProfileCut.lean.txt) retains s nongrowing into r, r growing to q, and the same terminal Profile. For q(j)=10 and q(j−2)=0 the theorem forces r(j)=14, ruling out its alternative 5. When r(j)=5 the proof forces q(j−2)=5 and locates the adjacent 10 and 2 in s. The source is in the OddProfile namespace. [Attempt 03](logs/OddProfileCut-03) compiled in 35.822701 s and passed official kernel replay on the same object in 21.909581 s. The [imported statement audit](OddProfileCutAudit.lean.txt) passed in 418.219176 s during shared-host contention. It reports only propext, Classical.choice and Quot.sound. The source SHA-256 is `3a31ed7df51ca8141813a7a005509644f90757286b5af0937cb95eb396cba9db`. The object SHA-256 is `3950dbd1fe2561a89391fcaca3ab1c39c859619a78ba001823074fb3f4cd630f`. The xz blob is `4fc402459efb70496bedcdb12d5bfbc5f4a3e4fb`. With the checked OddProfile object in place, run `python3 verify.py OddProfileCut` on its restored source and imported audit.

The key exclusion uses simultaneous_zero_carries at the inner zero. A central 5 in r would force a 10 two positions from the center of s. Another zero in r immediately to its left would contradict adjacent_zero_columns. The shifted relation from r to the next zero in q requires precisely that second zero. Attempts 01 and 02 retain the original failed arithmetic. The final version uses next_zero_overflow to recover the individual vanishing low digit, since the sum of the column equations alone loses this information.

## Checked extension to every central zero interval

[OddProfile.zero_band](P196/Direct196Overflow/OddProfileBand.lean.txt) drops the older s row entirely. Assume j≥3, the same full odd profile and previous r transition, q(j)=10, and q(i)=0 throughout any nonempty interval a≤i≤j−2. Then both ports of q vanish at each of these columns. The earlier width gives two cases.

- R=2j+1 forces r(j)=4, r(i)=9 and both earlier carries equal to 1 across that whole interval. In particular both carry bits disagree with the profile ports, including at the first column a.
- R=2j forces a single p in {0,1} for the entire interval. Each r(i) and r(i−1) equals 9p, and both earlier carries equal p. This gives one additional earlier coefficient at the low end.

There is no upper bound on the interval length. For equal widths simultaneous_zero_carries swaps the two actual bits at every zero. The growing proof instead uses the one-place displacement in next_zero_overflow. It recovers the extra column from both physical digit equations. The earlier five is excluded by the preceding module under its separate hypotheses.

[Attempt 01](logs/OddProfileBand-01) passed strict compile in 6.936 s, same-object replay in 4.100677 s and the [full imported audit](OddProfileBandAudit.lean.txt) in 0.830431 s. Only propext, Classical.choice and Quot.sound. The source SHA-256 is `30d8d4ebbc2d9c7b9ab9668dd1a04dd35be73faa4d2c638c58406fe8fd38d086`. The object SHA-256 is `cb3e621c5f04afcb8501e639c8b88839a375400a433ddda7f8cd3e6fd5107a9e`. The xz blob is `87d3d66336d32bf1ff08b00620f3278f99e58a65`. With the checked OddProfile object in place, run `python3 verify.py OddProfileBand`. The original run used an external single-module advisory lock.

## Checked literal-orbit selection

[OddProfile.select_middle and OddProfile.actual196_odd_middle](P196/Direct196Overflow/OddProfileOrbit.lean.txt) supply the stronger result on the ordinary 196 orbit. Assume only a canonical d of width 2j+1 at time t, its final carry 1, and a palindrome at t+1. The result derives t≥100, j≥3, canonical digits three steps back, both full earlier transition maps, the common profile and the joint classification. No earlier width, growth bit, first-hit premise or special outer prefix is supplied.

Write s, r, q for the pair sums at t−3, t−2, t−1 in that order. When q(j)=10 and q(j−2)=0 the coefficient q(j−1) must be 5. The earlier width now selects **one central value**.

- Width 2j+1 for r forces r at j−2 through j to be 9, 12, 4. Its five carries at j−2 through j+2 are 1, 1, 1, 0, 1.
- Width 2j for r forces r(j−1)=r(j)=14. Also r(0)=14, s has width 2j, and its final carry is zero.

The second case follows because an earlier growing output cannot have outer coefficient 14. The checked older-edge exclusion thus applies without any assumption on that previous carry. The nongrowing case instead uses the simultaneous-zero equations directly. The zero-band theorem is independently stronger for long intervals and does not need s.

[Attempt 02](logs/OddProfileOrbit-02) passed strict compile in 3.240686 s, official replay in 2.199862 s and the [two complete imported statement audits](OddProfileOrbitAudit.lean.txt) in 1.040897 s. Both endpoints depend only on propext, Classical.choice and Quot.sound. Source SHA-256 `7ba1e239329e82b0737babd34e3573f2d7359e7c03cbf8911b3a258d919681b3`. Object SHA-256 `26a61adf16c09e94d4b3c14251db56c9df708f497a11e44f1d82640759a74e66`. The xz blob is `577d1c597a2c5be2604d22a050d8c018f9be2455`. The [first attempt](logs/OddProfileOrbit-01) selected the other width equality during substitution. The repaired proof names the intended width equations explicitly, normalizes the reflected index and supplies a carry bound.

The extra providers are [BinaryOrbit and BinaryFrontier](https://github.com/taco-jpg/p196-algorithm/tree/4042e0ea190d9470201d4530478916e248465f96/research/checkpoints/direct196-overflow-binary-code/P196/Direct196Overflow) from PR521 and original main PrefixObstruction. The proof uses BinaryCore.previous_zero, CarryPartition.actual196_profile, representation_next and DecimalPrefixObstruction.canonical_columns_agree. With OddProfile and OddProfileCut in place, run `python3 verify.py OddProfileOrbit`. The original successful run used an external single-module advisory lock.

The result is necessary. It gives no guarantee that an actual hit occurs, that this central pattern must occur at a hit, or that either remaining width case is reachable. No all-time branch is closed.


## Separate unfinished construction

[Free odd T240 centre](free-odd/README.md) is a source-only handoff. It has no checked endpoint. It is independent of the five accepted local audits above.
