# Terminal zeros on actual decimal orbits

This inactive Lean checkpoint treats a decimal step from `x` to `y` where `y` has exactly `k ≥ 2` trailing zeros. The parent has canonical width `L`. Its pair sums are `q` and the child's are `r`, indexed from the outside starting at zero. The public namespace is `DecimalZeroProfile`. The decimal 196 problem remains open.

## Exact tests

* `exact_iff` in `Trailing.lean.in` gives the necessary and sufficient parent prefix. We have `k < L`, `q[0] = 10`, `q[1..k) = 9` and `q[k] ≠ 9`.
* `force` supplies growth to width `L+1` and one backward bit `b` through the entire strip. It forces `r[0] = 1`, `r[1] = b`, `r[i] + 9b = 9` for `2 ≤ i < k`, and `r[k] + 19b = q[k] + 10`. The low bit is 1 throughout the same run. If `b = 0`, the output has `r[k] ≥ 10` and the next addition cannot be palindromic.
* `Physical.lean.in` contains `physical_hit_iff`. The next addition gives a palindrome exactly when `q[k] ≥ 10` and every child pair with `k < i` and `2i ≤ L` has sum at most nine. Both canonical rows, the actual step and the identity of all active columns are retained.
* `complete_overlap` shows that `L ≤ 2k` implies `L = k+1`, `L` even, `y = 11·10^k` and a palindrome next. For `L = 2k+1`, `central_cut` gives the sole test `q[k] ≥ 10`. For `L = 2k+2`, `paired_cut` gives `10 ≤ q[k] ≤ 13`.
* `initial`, `advance` and `actual196` establish this physical invariant on the orbit starting at 196, including time zero. `actual196_hit_iff` joins each occurrence to time `t−1` and tests time `t+1`. The theorem makes no assertion that such an occurrence or the surviving hit conditions ever hold.

## Verification

The first two proof modules use only the unchanged `P196.Foundations.LychrelDigitSums`, Git blob `8a865176625283648a8a20dd2411ed77670eb0a2` at `24312e308a8bac32b6d3105f1531c98e688690c3`, SHA-256 `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`. Its reused object SHA-256 is `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`. The exact Lean 4.19.0 toolchain reported commit `6caaee842e94`. This checkpoint has no active import, registry or build configuration change.

The two original compiler logs are `log/Trailing.03.compile.log` and `log/Physical.01.compile.log`. The same-object replay and imported type/axiom output are in the matching `.check.log` files. All 13 public declarations in this first pair passed. Only `propext`, `Classical.choice` and `Quot.sound` appear. The initial-state proof uses only `propext` and `Quot.sound`. The object carriers are gzip-compressed with timestamps suppressed. Check their decompressed SHA-256 against the logs. The earlier failed tactic attempt and the shorter intermediate success are retained under `attempts/` and `log/`.

The following commands reproduce the proof checks in a clean scratch directory with `CHECKPOINT` set to this directory, `IMPORTS` pointing at the matching compiled provider root, and Lean 4.19.0 and the corresponding `lean4checker` on the path.

```sh
set -eu
mkdir -p obj/P196/HitPhaseWidth
for m in PairBudget Physical
do
  gzip -dc "$CHECKPOINT/objects/P196/HitPhaseWidth/$m.olean.gz" > "obj/P196/HitPhaseWidth/$m.olean"
done
export LEAN_PATH="$PWD/obj:$IMPORTS" LEAN_NUM_THREADS=1
for m in Trailing Physical ZeroRank ZeroWindow ZeroSharp ZeroTail ZeroFour ZeroGap ZeroLow ZeroHigh ZeroTriple ZeroTripleSharp ZeroOffsets ZeroQuadCarry ZeroQuadTable ZeroQuad ZeroQuadSharp ZeroCopies ZeroEmbed ZeroTen ZeroFirst ZeroPull ZeroAge ZeroNoHit ZeroInverse ZeroFixed ZeroTwoLow
do
  cp "$CHECKPOINT/$m.lean.in" "$m.lean"
  cp "$CHECKPOINT/${m}Audit.lean.in" "${m}Audit.lean"
  lean -j1 -o "obj/$m.olean" "$m.lean"
  lean4checker -v "$m"
  lean -j1 "${m}Audit.lean"
done
```

These are isolated module checks. Repository-wide acceptance, a safe all-time certificate and a decision of P196 remain outstanding.

## Zero-unit distance certificate

`ZeroRank.lean.in` imports the exact physical projection from [the 523 checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/49b1ec77ca9a44bd1fdcaa1dcdbe74ab3630a9f1/research/checkpoints/canonical-hit-phase-width). The unchanged providers `P196.HitPhaseWidth.PairBudget` and `P196.HitPhaseWidth.Physical` were reused read-only. Their object SHA-256 values are `81712b50f965253e329e3f97f6d44d81295a8d68e482e5038ea8d32c039f4196` and `0e77b8d4b2f4587ff49c598e3dab9c202ec637914cce88874c3561dbaa309a58`. Their original compiler receipts are [PairBudget](https://github.com/taco-jpg/p196-algorithm/blob/49b1ec77ca9a44bd1fdcaa1dcdbe74ab3630a9f1/research/checkpoints/canonical-hit-phase-width/logs/PairBudget-compile.json) and [Physical](https://github.com/taco-jpg/p196-algorithm/blob/49b1ec77ca9a44bd1fdcaa1dcdbe74ab3630a9f1/research/checkpoints/canonical-hit-phase-width/logs/Physical-compile.json). Identical imported objects are included as compressed carriers under `objects/P196/HitPhaseWidth/`. No new execution of these earlier proofs was needed.

`check_distance` verifies the minimum-distance recurrence to the first pair sum 10 over 18·19 states and both choices of the inner carry. `distance_le` gives the one-edge inequality. `starts` checks values 8 and 13 at (1,0) and (1,1), plus selected offsets at which every path fails the projected hit test. Both table checks are axiom-free. The other two public proofs use propext and Quot.sound. The exact commands and output are preserved in `log/ZeroRank.01.*.log`.

## Physical return times and sharpness

`ZeroWindow.lean.in` imports `ZeroRank` and `Physical`. Its `seen_next` uses the previous projection theorem on the actual canonical row. `distance_sound` lower-bounds the number of intervening steps before the units digit can next vanish. `skip_sound` transfers the projected impossibility of a hit at one selected offset to that same actual orbit, using the previous `hit_charge` theorem.

For the same bit `b` as in the first proof, `zero_window` gives the following bounds for every positive decimal seed after the specified zero-producing step. `actual196_window` supplies the consequence for every qualifying time t of the 196 orbit.

| Backward carry at the strip | Earliest possible next zero units digit | Excluded palindrome offsets |
| --- | --- | --- |
| 0 | t + 9 | 1, 5, 7 |
| 1 | t + 14 | 5, 7, 9 |

The offset-1 exclusion in the first row uses the immediate test. The other offsets follow from `skip_sound`. No return by any fixed deadline is asserted. The lower bounds cover returns of a *single* zero, even though the starting suffix has at least two zeros.

Both bounds are attained among **arbitrary positive decimal seeds**. `ZeroSharp.lean.in` verifies each whole step, exact suffix, canonical width, carry, endpoint and absence of any earlier positive-time zero units digit.

| Theorem | Seed x | y after one addition | First return measured from y | Value there |
| --- | ---: | ---: | ---: | ---: |
| `sharp_0` | 9912001 | 10914200 | 9 | 11891431090 |
| `sharp_1` | 999201 | 1102200 | 14 | 115916751060 |

These examples do not establish occurrence on the 196 orbit. In particular a zero-units gap is not a palindrome-free interval.

The window and sharpness modules add eight and two public theorems respectively. The first five modules together give 27 checked public theorems. See `log/ZeroWindow.01.*.log` and `log/ZeroSharp.02.*.log` for compilation, same-object replay, exact types and imported axioms. The first sharpness attempt had two superfluous tactics after solved goals. Its original source and diagnostics remain under `attempts/` and `log/`. No source in this directory enters the active build. Full repository acceptance remains separate.

## The three-zero extension

This continuation uses the exact earlier modules without running their proofs again. The carry and projection proofs are in `ZeroTail.lean.in`, `ZeroFour.lean.in` and `ZeroGap.lean.in`, in that dependency order. They add seven public theorems. The logs with suffix `.02.compile.log` and `.02.check.log` record the successful compilation, same-object kernel replay and imported type and axiom audits. The only endpoint axioms used are propext, Classical.choice and Quot.sound.

`delayed_nine` treats a growing parent with outer pair sum at least ten. At any active cut with low carry one, reflected carry zero and delayed high digit nine, the following row must have reflected carry one there. The proof traces the neutral run until it ends, using the true finite width and reflection. In particular the opening 15,9,9,9 cannot have two consecutive zero reflected carries at cut four. `high_eight` gives the second restriction used at the initial cut.

`four_projection` and `marked_next` attach the four-sum calculation and those carry constraints to the whole ordinary numeral. `forbid_sound` then rules out a zero units digit at each checked positive offset. An initial attempt to reduce the whole finite tree together terminated by signal 9. The unsuccessful source and first log remain in the checkpoint. The two smaller checked tables use one private theorem per distinct node. Each cites the earlier distance bound or one or two strictly shorter children. Repeated states can reuse the same proof. `ZeroLow` has 679 nodes and `ZeroHigh` has 1,310. To regenerate only their text in fresh scratch, copy `ZeroRank.lean.in` as `ZeroRank.lean` and invoke `python3 "$CHECKPOINT/gap_tables.py.in"`. No Python output is trusted by the proof.

`ZeroTriple.lean.in` supplies the missing entrance conditions on the real orbit. In particular, a high-bit entrance with fourth sum nine forces the old fourth sum to be eighteen, so the new fifth sum is at least eight. The two table roots cover every possible fourth sum. `triple_spacing` applies to each physical step with **k ≥ 3**, and `actual196_triple_spacing` applies to the ordinary orbit from 196. `ZeroOffsets.lean.in` projects three further actual steps and uses the checked two-column exclusions to prove `actual196_triple_offsets`.

| Backward bit | Lower bound on the next positive zero-units offset | Excluded palindrome offsets |
| --- | ---: | --- |
| 0 | 14 | 1, 5, 7, 9 |
| 1 | 21 | 5, 6, 7, 9, 12 |

`ZeroTripleSharp.lean.in` proves sharpness for positive decimal seeds. Each example has exactly three trailing zeros at the indicated y.

| Theorem | Seed x | y after one addition | First return measured from y | Value there |
| --- | ---: | ---: | ---: | ---: |
| `sharp_triple_0` | 9993001 | 10997000 | 14 | 1149730047950 |
| `sharp_triple_1` | 99993001 | 110033000 | 21 | 11692932893382070 |

The two table proofs passed at attempt 01. `ZeroTriple`, `ZeroTripleSharp` and `ZeroOffsets` passed at attempt 02, with the original errors and sources retained. The matching compile and check logs give exact commands, SHA-256 values, same-object replay and imported types and endpoint axioms. These five modules add 15 public theorems to the 34 at [the carry checkpoint](https://github.com/taco-jpg/p196-algorithm/commit/49a5b420c197207ba2f423dd496186a5532e0aa6), bringing the total to 49 across 13 modules. Only propext, Classical.choice and Quot.sound occur. The gap bound alone does not exclude other palindrome times. No membership of these examples in the 196 orbit is asserted.

## The four-zero extension

`ZeroQuadCarry.lean.in` proves the restrictions needed at the next cut for **k ≥ 4**. With b = 0, the first four sums are 1,0,9,9 and `strip_reflected` propagates the carry from the hot pair at k back to cut four. With b = 1 the sums are 1,1,0,0, and the fifth sum is at most nine. If the first two reflected bits at cut four are 1,0, the fifth sum goes from nine to nine to eighteen. The third bit is forced to one. The formal path classification is `high_four_paths`. Each step keeps the complete canonical numeral, including its width and positive leading digit.

`ZeroQuadTable.lean.in` proves four roots with 1,367 shared private nodes. To regenerate its text in a fresh directory containing `ZeroRank.lean`, run `python3 "$CHECKPOINT/gap4_tables.py.in"`. Only the Lean proof terms establish the bounds.

`ZeroQuad.lean.in` contains `quad_spacing` and `actual196_quad_spacing`. At any t with at least four terminal zeros, any later zero units digit at t+j requires **j ≥ 22+6b**, with b computed on the same physical predecessor. All the prior exclusions of palindrome times still apply. The new return bounds are sharp among positive decimal seeds by `ZeroQuadSharp.lean.in`.

| Theorem | Seed x | y after one addition | First return measured from y | Value there |
| --- | ---: | ---: | ---: | ---: |
| `sharp_quad_0` | 99990300001 | 109990610000 | 22 | 109015802932929751100 |
| `sharp_quad_1` | 99999310001 | 110000710000 | 28 | 11575813133773313175850 |

The four modules add 13 checked public theorems to [the three-zero checkpoint](https://github.com/taco-jpg/p196-algorithm/commit/05323f4be05aef0e66ac334a774e6c6a12f27d1b), for 62 across 17 modules. In `log/`, the matching compile and check logs for `ZeroQuadCarry` are attempt 02, the other three are attempt 01. The initial tactic error was preserved. All endpoints use at most propext, Classical.choice and Quot.sound. The examples only establish sharpness over arbitrary seeds. The theorem does not show that the literal 196 orbit reaches these cases or avoids every palindrome.

## An arbitrarily long comparison with decimal ten

This part treats the case b = 1. It gives a horizon growing with the actual suffix length k. For **every** positive j with j+2 ≤ k, let A be the j-th decimal reverse-and-add iterate of the number 10, of canonical width w. Let B be the j-th iterate of the current k-zero row y. Then the following statements hold.

* B has canonical width w+L−1. Both the leading and trailing w digits of B reproduce the entire decimal numeral A. The next k−2−j columns in from each end are zero. The statement allows compatible overlap.
* All powers of ten divide B exactly when the corresponding powers divide A. In particular their units digits agree. A palindrome at B requires one at A. For a necessary and sufficient test, also compare the reflected digits in B at precisely the central indices i with w+k−2−j ≤ i and 2i < w+L−1.

In `ZeroCopies.lean.in`, `copy_carries` and `copy_update` prove simultaneous growth and the preservation of both copies by the exact decimal update. A zero column resets the incoming carry immediately before the upper copy. In `ZeroEmbed.lean.in`, `high_ten` uses the actual pair prefix 1,1 followed by k−2 zeros for the base case. `high_copies` then inducts on j. `actual196_high_copies` includes the previous physical growth step on the literal 196 orbit. The sharper divisibility and palindrome equivalence are `embedded_suffix` and `copy_hit_iff` in `ZeroFirst.lean.in`.

### Exact first return when k ≥ 63 and b = 1

`ten_first61` in `ZeroTen.lean.in` checks every transition and test for offsets 1 through 61 of decimal 10 in Lean. Its untrusted text generator can be run in an empty directory as `python3 "$CHECKPOINT/ten_window.py.in"`. The predicates are `TestTen` and `TenHit`.

`high_test` gives the exact zero and palindrome tests for j ≤ 61 with j+2 ≤ k. `actual196_high_first61` proves that, for every t satisfying the stated entrance with k ≥ 63 and b = 1, the next zero units digit occurs **exactly at t+61**. Among those 61 positive offsets, the only potential palindrome times have offsets **1, 2, 3, 4, 10, 11, 17, 27, 34**. The middle test is still required there. In particular this does not establish the presence of such a suffix or a hit on the 196 orbit.

The four new modules add 16 public theorems to [the four-zero checkpoint](https://github.com/taco-jpg/p196-algorithm/commit/71afeaf48fe858666b0708e164751253a32cd3a9), for 78 across 21 modules. The first `ZeroCopies` tactic errors are retained. Its successful logs are attempt 02 and the other three are attempt 01. All use the original compiled foundations. Commands, source, object digests, same-object kernel replay and explicit imported endpoint axioms are in the matching logs. Only propext, Classical.choice and Quot.sound occur. Full repository acceptance remains separate.

## Exactly two trailing zeros exclude the very next palindrome

`DecimalZeroProfile.actual196_two_no_hit` in `ZeroNoHit.lean.in` proves

```lean
∀ t, ExactZeros (orbit 196 t) 2 → ¬ Palindrome (orbit 196 (t+1))
```

The statement has no carry, width, age or history premise. `wide_two_no_hit` gives the same exclusion for every seed of width at least five at t ≥ 7. Exactly two is essential to the proof. No assertion is made here about the next palindrome after three or more zeros.

`ZeroPull.lean.in` checks a backward restriction even for a sequence of arbitrary reflected bits on the four-column projection. For each of six target predicates, the outer check uses all 18·19·2 possible triples of the two pair sums and the incoming bit. For each surviving pair, the inner check takes all 19·19·2 choices of the next two sums and the last bit. The predicates `exclude0` through `exclude5` and the entire checked tables are expressed directly in Lean. A first direct arithmetic attempt left unsolved goals and is preserved. The successful proof uses finite reductions in the kernel.

`ZeroAge.lean.in` proves closure with an explicit age at every true width at least five. After six transitions, a row beginning 10,9,c,d with c ≥ 10 must have c = 17 and 13 ≤ d ≤ 16. For a physical two-zero entrance, the low bit already obstructs a hit. With the high bit, `two_high_obstruction` computes the next third and fourth sums as 8 and d−1. The latter is at least twelve and precludes a palindrome on the following addition. The leading sum is one, so the growing palindrome case cannot intervene.

The argument reuses `four_projection`, `physical_step`, `DecimalWidthGrowth.numeric196_width_bounds` and `Lychrel196.no_palindrome_through_100`. It needs no new execution of the initial 196 segment. The projection restriction covers arbitrary inner-bit paths, including those with no physical realization. The earlier physical exclusions of [5,4,15] and [10,9,11] are recorded in [PR 508](https://github.com/taco-jpg/p196-algorithm/pull/508). The growing history work is in [PR 539](https://github.com/taco-jpg/p196-algorithm/pull/539).

The three modules add 15 checked public theorems to [the two-copy checkpoint](https://github.com/taco-jpg/p196-algorithm/commit/3599a0f9e278d1c42ecc15e3ade0a08711bcf777), for 93 across 24 modules. `ZeroPull` succeeded at attempt 02, the other two at attempt 01. See matching compile and check logs for exact commands, object digests, kernel replay, types and endpoint axioms. Only propext, Classical.choice and Quot.sound occur. The global problem remains open.

## A closed invariant removes the residual two-zero branch

`ZeroInverse.lean.in` recovers the correlated predecessors of the remaining prefix 10,9,17. The finite outer tests range over 18·19·2 inputs, retaining the carry bit when the outer pair matches. Each named predecessor then has a check on 19·2 inner choices for a three-sum target or 19·19·2 choices for a four-sum target. All reductions run in the kernel.

`ZeroFixed.lean.in` proves `protected_step` at every canonical width above four. The invariant `Fixed` contains a condition on the **actual reflected carry**, in addition to restrictions on the four sums. An incoming transition to 1,6,4,9 requires 10,14,9,9 with bit zero at cut four. By `ten_fourteen_delay`, a direct application of the earlier `delayed_nine`, this forces bit one at that cut on the next row. The transition from 1,6,4,9 to 2,12,8,18 would instead require bit zero. The other inverse route passes through 14,9,8 and then backward through 7,4,14 and 3,12,6 to the already forbidden head 1,16,2. Together these remove the last possible predecessor of 10,9,17.

`ZeroTwoLow.lean.in` proves `protected_base` at time four using the original `Lychrel196.first_steps`, the canonical row at time three and ordinary overflow. `actual196_protected` proves closure for the full literal orbit after this base. `actual196_two_low` then gives the following statements at **every** time t with exactly two trailing zeros.

* t is greater than four. On the actual parent of width L, the backward carry b is zero and q[2] ≤ 8.
* The new pair sums begin 1,0,10+q[2]. In particular the zero-bit conclusion is intrinsic to this orbit for this exact suffix.
* `actual196_two_next` gives the sums 2,1 on the following row. The earlier immediate exclusion still applies.

This strengthens [the earlier conditional obstruction](https://github.com/taco-jpg/p196-algorithm/commit/913065b142aa2a781021cddaaa637cbc8e5c595b). It removes the high-bit **entrance**, independently of any palindrome hypothesis. The three modules add 16 public theorems, for 109 across 27 modules. All three passed at attempt 01. Exact Lean 4.19.0 commands, same-object replay, type checks and imported endpoint axioms are preserved in the matching logs. The only axioms used are propext, Classical.choice and Quot.sound. No exclusion for k ≥ 3 follows from the two-zero conclusion. The whole-orbit problem remains open.
