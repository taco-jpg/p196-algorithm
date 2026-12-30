> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/earlier011-second-column/MIDDLE.md).

# The distance to the center

The five physical rows R,G,E,Q,D and their assumptions are those of [the common first departure](DEPARTURE.md). The namespace prefix is `P196.Direct196Nongrowth`. Each source file is below `P196/Direct196Nongrowth` in this checkpoint. The results below are independent of any earlier U,V rows or any assumed orbit of 196.

## A single middle index

`GrowingTenMiddle.single_center_impossible` rules out N=2j+1 from the exit range, the common values, the G→E→Q→D maps with growth flags 1,0,0 and only the bound D[j+1]≤9. The R middle would have to be even. Its two possible values force the following center calculations at k=j+1.

| R[j] | G[k] | E[k] | Q[k] | D[k] |
| --- | --- | --- | --- | --- |
| 14 | 4 | 8 | 18 | 16 or 18 |
| 16 | 6 | 12 | 6 | 12 or 14 |

Both rows contradict the single bound. The argument uses the existing even_center_overflow and odd_center_no_overflow equations from the pinned LychrelDigitSums provider. The theorem `GrowingTenMiddle.before_middle` attaches this exclusion to the common physical witness. It preserves the prefixes, actual carries and full ExitCases, and strengthens 2j<N to 2j+2≤N.

With the same pinned Lean 4.19.0, official checker, dependency paths and isolated runner as in DEPARTURE.md, the checks were

```sh
python3 run.py GrowingTenMiddle compile 02
python3 run.py GrowingTenMiddle replay 02
python3 run.py GrowingTenMiddle audit 02
```

All three returned zero on unchanged inputs in 4.296, 2.883 and 0.546 seconds. Exact arguments, source and object digests and outputs are recorded in the corresponding logs/GrowingTenMiddle.*.02.json. The imported 23-argument exclusion uses only propext and Quot.sound. The 21-argument combined statement also uses Classical.choice. The rejected first version had an unqualified reference to OverflowNormalizationNine.outer_large_overflow, now corrected. Its source and log are retained. No prior provider was rebuilt.

## A paired middle

`GrowingTenMiddlePair.pair_only` takes N=2j+2, the common values, the two growth and two nongrowth maps, the actual exit correlations and the single bound D[j+1]≤9. The theorem forces the following profile. The entry of R at j+1 follows by reflection and G[j] and E[j] follow from the common values.

| Index | R | G | E | Q | D |
| --- | --- | --- | --- | --- | --- |
| j | 16 | 6 | 16 | 13 | 6 |
| j+1 | 16 | 14 | 11 | 4 | 9 |

The reflected E,Q carries at j+1 are 1,0. The reason for the elimination is local. For a candidate exit a, the next two center values are G[j+1]=2((a+1) mod 10) and E[j+1]=3a−37. For a=14 or 17 the two E center entries give the wrong reflected carry for ExitCases. For a=15 the D center is 16. The last alternative fixes the displayed numbers.

`GrowingTenMiddlePair.classified_middle` returns one and the same first high j≥3 with 2j+2≤N, the full incoming correlations and the equality implication. `GrowingTenMiddlePair.minimal_width` yields N≥8 and the explicit numerical implication at N=8. No local realization is needed in these proofs.

```sh
python3 run.py GrowingTenMiddlePair compile 01
python3 run.py GrowingTenMiddlePair replay 01
python3 run.py GrowingTenMiddlePair audit 01
```

The module is unchanged from `604dbd21869b1f067195cdcb18400773ca7f4f94`. All three checks passed in 6.294, 1.470 and 1.209 seconds, respectively. The exact commands, digests, timings, input checks and output are in logs/GrowingTenMiddlePair.*.01.json. The imported checks apply the full 25, 21 and 21 arguments. All three proofs use only propext, Classical.choice and Quot.sound.

## Scope

The [paired-center realization](FAMILY.md) shows that the width bound is attained by general starting integers. None of these statements determines whether a row in this family occurs on the orbit of 196. All modules remain outside the active build.
