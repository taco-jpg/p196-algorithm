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

## Work in progress

The GrowingTenMiddlePair and GrowingTenFamily sources in this increment are unchecked candidates. The former asks which exit value remains when 2j+2=N. The latter proposes a family with a central pair of 16s on a row of nines and explicit carry traces for the next four maps. It does not yet establish the maps or a first palindrome. Neither candidate is a checked import. All files are outside the active build and no P196 solution is claimed.
