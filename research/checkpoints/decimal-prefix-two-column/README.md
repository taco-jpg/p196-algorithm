# Finite decimal prefixes with incompatible second-column extensions

Base [24312e30](https://github.com/taco-jpg/p196-algorithm/commit/24312e308a8bac32b6d3105f1531c98e688690c3). Research checkpoint outside the main build. P196 remains open.

The [accepted one-column checker](https://github.com/taco-jpg/p196-algorithm/issues/192#issuecomment-6309537252) correctly rules out a lift when its final set is empty. Here a final set is **nonempty**, yet no physical orbit realizes the specified five rows starting at width at least k+2. This is a counterexample to the converse. The original rank-tree obstructions and one-column implications stand unchanged.

All new declarations are in `PrefixCycleLift.TwoColumn`. Each listed trace uses the original `SevenColumnProjection.ForwardAdmitted` on all four transitions. In each family the last number in the witness belongs to `PrefixCycleLift.run rows (List.range 19)`. Every assignment of TWO additional bounded coefficients per row fails, even allowing a separate high incoming bit on each transition.

| Slice | k | Added coefficient down the five rows | Original cycle and zero-based starting index, decreasing | Status |
| --- | --- | --- | --- | --- |
| One | 7 | 9,11,4,9,9 | 138 at 278, 198 at 502, 626 at 164 | checked |
| Six | 7 | 9,16,14,9,9 | 248 at 437, 790 at 31, 911 at 46 | checked |
| Three | 8 | 9,13,8,9,0 | 275 at 752 | checked |

For each checked suffix X, `SliceX.lean.txt` contains `survivesX`, `noTwoX` and `noOrbitX`. The first supplies a witness by the existing `Lift.step` and `lift_survives`. The second checks all possible extra coefficient pairs by an arithmetic contradiction. The third applies `observed_two_lift` in `TraceBridge.lean.txt` to arbitrary consecutive ordinary integers on the orbit of any seed, including growth and overlapping reflected windows. There is no assertion that the original cycles model a 196 orbit, that these are the only possible histories, or that any palindrome-prefix class is excluded.

## The missing correlation

In `CarryCut.lean.txt`, `extremal_two_steps` starts with growth, low input zero and delayed high digit d+u for d ≤ 6, where u is the high carry from the first additional column. Next require nongrowth with low and reflected carry one. After these two edges the first additional coefficient is at most 2d+2. Equality forces the adjacent coefficient to be zero. In One the first additional coefficient must reach 4 for the remaining edge requirements, so its neighbor is zero precisely where the one-column witness needs a carry from it. The other cuts change the delayed digit and the third transition. The proof applies to the **same pair** on consecutive edges.

The replacement obligation is to propagate both additional coefficients jointly, including the full shifted high output on growth. A surviving pair test is again only necessary. For any physical sufficiency claim one must exhibit compatible whole words, correct width and center, and actual transitions through all rows.

## Evidence and reproduction

`bind_slices.py` checks the base-19 little-endian unpacking after discarding the low carry bit against the supplied source rows. Run `python3 research/checkpoints/decimal-prefix-two-column/bind_slices.py` from the checkout root with the original cycle files. Exact packed values and cycle-source hashes are in `evidence/binding.log`. This provenance check is computational. The Lean claims quantify over the displayed literal lists. `select_trace.py` is an optional exploratory search through the original cycle files with lengths at most ten edges and one or two extra coefficients in 0..18. Its output is not used to establish impossibility.

Lean 4.19.0, pinned checker e11f65c651edd58d68ba260015d2bfde5102cd7f. Reuse the exact ten imported objects listed in `evidence/providers.log`. Eight were already shared. Only missing unchanged Checker and NumericBridge objects were recovered from the pinned main sources, without new theorem credit. Set LEAN_PATH to an isolated directory containing this P196 provider hierarchy and CHECKER to the official lean4checker executable. Copy each checked .lean.txt file into a fresh directory with the final .txt suffix removed. For M in CarryCut, TraceBridge and the checked Slice modules in dependency order run

```sh
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true -o "$LEAN_PATH/$M.olean" "$M.lean"
"$CHECKER" "$M"
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true "${M}Audit.lean"
```

`verify.py` is the original per-module driver. It writes logs into evidence/ and failed variants into attempts/ in its working directory. Use a fresh directory with those subdirectories to keep this record unchanged. Logs include exact commands, three exit codes, elapsed times, source/object hashes and complete imported endpoint types and axioms. Each checked module passed all three checks on the same object. Axioms across checked endpoints are confined to propext, Classical.choice and Quot.sound. No full repository verification or canonical catalog integration is claimed.
