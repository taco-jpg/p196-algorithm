# FourHistoryOSixthCover

**Status: THREEPASS on the first, unchanged source.** This theorem covers both actual Q-tail arms of the four-row O9 history. Under the original nineteen canonical hypotheses, the current O column-sum prefix of length six is either

```
[10,0,2,0,9,9]
```

or

```
[10,0,2,0,9,18].
```

These are folded column sums, not decimal digit prefixes. The theorem does not assume a Q-tail value, does not assert either prefix occurs, and does not resolve P196.

## Exact mathematical scope

The supplied canonical digit rows represent one positive-seed reverse-and-add orbit at times `t-3,t-2,t-1,t`, with `t>=4`. The initial hypotheses on the current row are O first five column sums `[10,0,2,0,9]`, current width at least five, and the actual Q outgoing carry equal to one. There is no extra tail, predecessor, or carry-state choice.

The result retains `R=Q`, `Q+1=P`, `P+1=O`, all three exact `nextWidth` equations, all three complete column maps, and the derived lower bounds `R,Q>=7`, `P>=8`, `O>=9`.

The proof directly reuses the accepted O3 and P9 grandparent theorems to derive `Q[4]=9` or `Q[4]=18` for this actual Q row. The tail-nine arm reuses `FourHistoryTailNineExtension.canonical_tail_nine_o_six_and_width_twelve`, giving the first O prefix immediately.

For the tail-eighteen arm, the accepted `FourHistoryTailEighteenContinuation.canonical_o100209_tail_eighteen_sixth_profile` gives `P[5]=8` or `P[5]=9`. The accepted O3 profile already supplies `P[4]=9`, `lowP[5]=1`, and `backP[4]=backP[5]=0`. Consequently the same actual growing P-to-O map gives

```
O[5] + 10*lowP[6] = P[5] + 10.
```

When `P[5]=9`, the proof uses the accepted `raw_p_nine_forces_o_nine` directly. When `P[5]=8`, the low-column equation forces `lowP[6]=0`, hence `O[5]=18`. This second scalar implication is the only new raw normalization lemma. No inverse scan, rank search, numerical experiment, or accepted-provider execution was performed.

## Public Lean endpoints

Namespace: `P196.Direct196Nongrowth.FourHistoryOSixthCover`.

| Theorem | Arguments | Conclusion |
|---|---:|---|
| `raw_p_eight_forces_o_eighteen` | 14 | The actual growing P-to-O map with the already forced carries and `P[5]=8` gives `lowP[6]=0` and `O[5]=18`. |
| `canonical_o100209_sixth_cover` | 19 | The original four-row hypotheses give the two O six-column alternatives, while preserving all three widths and complete maps. |

The imported audit saturates all fourteen or nineteen arguments and expands the prefix lists. Its canonical statement contains no Q-tail premise. The age shift is `(t-1)-2=t-3` and `(t-1)-1=t-2`; the O3 age-four and P9 age-three thresholds are both respected.

## Exact accepted artifacts

| Artifact | Bytes | Git blob | SHA-256 |
|---|---:|---|---|
| Lean source | 6,163 | `5cae82094004c132d9272c2e1f269388b8be1856` | `61bd8483f704c9ebe5c8380287e8629b7e2691824858ef56023e0f21d31b0705` |
| Compiled object | 810,488 | `1a1241ada217c42340cf644d9a9fc595ad5b524a` | `a59bbdf371c5134d77d20564b44015fb48a4b57b9fade131a2e2c95986da4f7b` |
| Imported audit | 1,932 | `4ca13afee1735ed77d33f375ad8f61fab428ba94` | `98595a8daaac4fc463eeebf3899eb994ee2171de1d3e0e5ea1f36c1b7eb866b6` |

## Verification receipt

`RESULT.json` contains the exact commands, elapsed times, source/object hashes, and corresponding logs. `PLAN.json` pins the twenty imported source/object pairs and their full local import closure. All accepted dependencies were consumed through read-only object symlinks and remained byte-identical before and after execution.

| Stage | Wall time | Result |
|---|---:|---|
| Strict Lean 4.19 compile | 3.930 s | PASS |
| Official same-object kernel replay | 1.738 s | PASS; object unchanged |
| Full imported statement/axiom audit | 0.569 s | PASS; object unchanged |

The raw lemma uses only `propext` and `Quot.sound`; the canonical endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`. There are no admitted proofs, custom axioms, native-decide certificates, or unverified dependencies. The resource bounds were 8 GB address space, 1,200 seconds per stage, and one compiler thread. Highest recorded child RSS was 484,244 KiB. No proof repair or retry was required.

This checkpoint belongs to `p196-531-o100209-sixth-column-two-arm-continuation/f1`. All native command/result/log files and source artifacts are bound by `MANIFEST.json`. The earlier modules and their exact accepted artifacts remain unchanged.
