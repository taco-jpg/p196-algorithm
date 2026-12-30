> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/decimal-prefix-two-column/README.md).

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

## General interior theorem

[InteriorCut.lean.txt](InteriorCut.lean.txt) passed strict compilation, official replay and six imported audits on attempt two. [The original log](evidence/InteriorCut.2.log) contains the exact endpoint types. The first draft and error log are preserved separately.

For four admissible rows Qᵢ of widths Wᵢ, let gᵢ=cᵢ(Wᵢ), lᵢ=cᵢ(j+1), uᵢ=cᵢ(Wᵢ−j−1) be their true final, forward and reflected carries. Assume every j+2 is in the row and the next row agrees with the full normalized update at each old index for the first three transitions. The theorem `no_cut` rules out all of the following when g₀=1, l₀=0, g₁=0, l₁=u₁=u₃=1.

| Q₀(j) | Additional observations at row 2 |
| --- | --- |
| 1 | g₂=l₂=u₂=0 |
| 6 | g₂=0, l₂=u₂=1 |
| 3 | g₂=1, l₂=0, Q₂(j)=1 |

This has no restriction on the other prefix coefficients, no parity assumption, and no palindrome requirement. At growth/flat/growth schedules `CarryCut.lean.txt` also supplies the two-cell-only obstruction `no_rise3_rise1` without any assumption of a complete orbit. It can be used with separately verified local update equations.

[PhysicalCut.lean.txt](PhysicalCut.lean.txt) passed [all three checks](evidence/PhysicalCut.2.log) on the second attempt. The original canonical rows at any ordinary times t through t+3 now supply all needed equations for `actual_no_cut` when j+3 ≤ initial width. `alternating_cut` derives the missing low zeroes from the two small coefficients and concludes the reflected bit at time t+3 is zero.

[ShortWidths.lean.txt](ShortWidths.lean.txt) passed [all three checks](evidence/ShortWidths.1.log). For each earlier literal trace, `allWidthsOne`, `allWidthsSix` and `allWidthsThree` rule it out at **every starting width at least k**. If the starting width is k or k+1, reflection would identify the last visible coefficient with the first or second, contradicting the stated row. Smaller widths have no full physical k-prefix. [Additional objects](objects/boundary.tar.xz) and [hashes](objects/boundary.manifest) are preserved.

### Pending work at this snapshot

`EndCut.lean.txt` is queued for an endpoint extension at arbitrary offset. `MultiScan.lean.txt`, `ScanHistory.lean.txt` and `ScanSlices.lean.txt` are uncompiled proposed extensions for an executable arbitrary-depth test and its connection to ordinary histories and the three witnesses. No mathematical credit is claimed for those four drafts. The checked scope here is eight modules with 55 audited declarations.

[First object archive](objects/first.tar.xz) contains the original five modules, InteriorCut and the two restored unchanged dependencies. The [manifest](objects/first.manifest) records each uncompressed SHA-256, followed by compressed length, SHA-256 and Git blob hash. The other eight providers are pinned in the original provider log. The archive uses relative paths under the verification library root. The checkpoint adds no active modules.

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
