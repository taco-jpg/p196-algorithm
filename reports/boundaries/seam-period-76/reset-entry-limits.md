# Six original reset edges and exact phase6 entry limits

This package combines six consecutive original physical transitions with exact restrictions on entry into their reset sources. **LEAN-VERIFIED:** 11 new modules /26 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

## Forward family

For a finite raw coefficient word `U` with every coefficient at most18, define

```lean
K := (10 :: U) ++ [s,3,7]
Q7 := incomingTail 16 7 K
Q8 := tailOut 16 7 K
Q9 := tailTenOut (tailOutCore 16 7 K)
Q10 := oddNineOut Q9
Q11 := nextSeam 10 Q10
Q12 := oddNineOut Q11
Q13 := nextSeam 12 Q12
```

The complete first word is `[8,16] ++ ((10 :: U) ++ [s,3,7]) ++ [7]`. `reset037_six_original_edges` proves all six original checks at phases7 through12 for `s=0`, with no extra carry premise. `reset_s37_six_original_edges` proves those checks for `s<=9` under the actual prefix condition

```lean
s + (norm 10 (10 :: U) 1).2 <= 9
```

`reset9_six_original_edges` specializes to `(norm 10 (10 :: U) 1).2=0`. This is a sufficient forward-construction condition; necessity for every other accepted chain is not claimed. Adjacent edges use the same complete words `Q8` through `Q12`. If `U.length=11`, the two width endpoints prove that all seven words have width18. The acceptance statements also cover other lengths.

Both normalization directions of the reset are explicit. The phase10 suffix becomes `[r,1,13]`, with `3<=r<=4`. The leading source10 fixes the relevant high exit, while terminal7 fixes the low exit. The phase10 head lies in5..6, proving that its suffix decomposition has a nonempty prefix. The exact phase10 window gives target suffix `[r+1,5]` while retaining the discarded final5. Its original phase11 successor ends10, supplying phase12 acceptance with the exact discarded right border2.

## Original phase6 projection and small-parameter exclusion

`Reset037Backward.phase6_projection` assumes only

```lean
mwedgeOK 10 (localEdge 6 Q (A ++ [s,3,7,7])) = true
```

It derives `Q=P++[a,b,c,d]`, `A.length=P.length`, source coefficient bounds, the complete prefix equality, and final window coefficients `[3,7,7,5]`. Source width, bounds, and carries are not additional premises.

The original frame6 is retained: low inlet0, high inlet1, low border containing the actual low exit, high left coefficient `1+actualHighExit`, no high right border, and discarded target-right5. Equal-length splitting of the complete zip yields the prefix

```lean
List.zipWith (· + ·)
  ((norm 10 P 0).1 ++ [(a + (norm 10 P 0).2) % 10])
  ((1 + (norm 10 P.reverse kA).2) ::
    (norm 10 P.reverse kA).1.reverse)
```

Here `kA` is the actual reverse carry after the four source-tail coefficients. This prefix is exactly `A++[s]`. The fixed scalar theorem `tail_scalar_nine` forces its displayed low digit to be9 from the four actual rows. All introduced quotient variables retain their defining equations. The last prefix coordinate therefore gives `s=9+h` for a natural high coefficient. `phase6_target_s377_ge_nine` proves `9<=s` at every width. `phase6_small_s377_impossible` excludes every target ending `[s,3,7,7]` with `s<=8`; `phase6_reset037_impossible` covers the literal reset037 target for arbitrary `Q` and `U`.

## The conditional9 entry restriction

The scalar constraint alone permits `s=9`. `Reset9Ancestry.tail_scalar_ports` imports that constraint unchanged. The possible first-coefficient/low-inlet pairs are `(9,0)`, `(8,1)`, and `(18,1)`; the first scalar row, whose sum is3, eliminates the last two and forces the actual reverse carry to be1. The remaining prefix is `ninePrefix P`:

```lean
List.zipWith (· + ·) ((norm 10 P 0).1 ++ [9])
  ((1 + (norm 10 P.reverse 1).2) ::
    (norm 10 P.reverse 1).1.reverse)
```

For bounded `P` with actual low exit0, `nine_prefix_positive` proves that this shifted prefix has positive normalized exit from0. The induction covers the complete finite word, including arbitrarily long terminal runs of9. The empty case gives `[11]`; a last source9 preserves the shorter prefix's positive carry; a last coefficient at most8 makes the displayed output end at least10.

The exact original prefix equality is `ninePrefix P=A++[9]`. If `norm 10 A 0` had exit0, the final9 would keep that exit0, contradicting positivity. Thus `phase6_suffix9_prefix_ne_zero` proves

```lean
mwedgeOK 10 (localEdge 6 Q (A ++ [9,3,7,7])) = true →
  (norm 10 A 0).2 ≠ 0
```

For `A=[8,16]++(10::U)`, normalization of the first two coefficients from0 supplies inlet1. `conditional9_ancestry_forces_one` gives actual exit1 for bounded `U`. `conditional9_no_phase6_predecessor` excludes the conditional9 source with its defining zero-exit premise. This last exclusion requires no separate coefficient bound or width hypothesis on `Q` or `U`.

## Modules and verification

| Module | Endpoints | Role |
| --- | ---: | --- |
| `ResetSevenSuffix` | 1 | Exact zero-reset forward suffix |
| `PhaseTenResetSeven` | 2 | Original phase10 acceptance and terminal10 identity |
| `PhaseTwelveTailTen` | 1 | Original phase12 terminal10 acceptance |
| `ResetSevenAssembly` | 4 | Connected zero-reset edges and widths |
| `ResetVariableSuffix` | 1 | Parameterized suffix with actual prefix bound |
| `ResetVariableAssembly` | 5 | Parameterized edges and conditional9 specialization |
| `TailScalar` | 2 | Fixed scalar constraint and small-sum contradiction |
| `OriginalProjection` | 4 | Complete original phase6 projection and s<=8 exclusions |
| `PrefixCarry` | 1 | Arbitrary-length shifted-prefix positive carry |
| `TailPorts` | 2 | Actual scalar ports and prefix exit consequence |
| `ActualAncestry` | 3 | Original suffix9 and conditional9 entry restrictions |

All11 frozen proof bodies and 26 endpoint names are preserved. Publication changes only14 import lines. The three roots `ResetSevenAssembly`, `ResetVariableAssembly`, and `ActualAncestry` cover exactly the11 new modules. Already published `N76SevenEdgeLimit.TailSevenAssembly`, `N76SevenEdgeLimit.PhaseNineEleven`, and `N76AdjustableEntry.PhaseSixAdjustable` remain external dependencies.

The11 final modules have22 source-matched successful compilation/replay invocations: approximately158.827 seconds combined wall time,152.705 CPU seconds, and peak795056KiB. Thirteen endpoints include standard `Classical.choice`: the four zero-reset assembly endpoints, the five parameterized assembly endpoints, `tail_scalar_ports`, and the three `ActualAncestry` endpoints. The remaining13 use only `propext` and `Quot.sound`. No endpoint uses an added axiom or unchecked proof placeholder.

Ten failed preliminary builds and three successful superseded bounded8 checks are retained with exact source snapshots, receipts, and logs, separately from final evidence. Candidate preparation runs no new proof, kernel replay, numerical query, or fixed-input mutation.

## Attribution and scope

The forward modules reuse the earlier phase7/8/9 interfaces, deterministic successor and width laws, phase9-to11 frame transport, digit-pair bounds, and complete normalization methods. The parameterized result explicitly extends the zero-reset proof; copied helper identities receive no separate novelty claim. The inverse result separately credits its fixed scalar proof, complete original projection, and arbitrary-length prefix induction.

The entry exclusions apply to these exact reset shapes and actual prefix conditions. They do not exclude suffix9 targets with prefix exit1, other reset families, other phase schedules, or arbitrary N228 seams. This package gives no phase13 acceptance, source return, closed cycle, all-time decimal family, ordinary196 orbit entry, or proof or disproof of the196 conjecture. Later terminal5 and higher-tail constructions are separate work.

## Original repository gate

`python3 tools/verify.py --changed 34c5c5a4c8128f538a0e93da32a07d5fba186d19` passed: 11 builds/11 fresh official kernel replays/26 audits;194.827993seconds wall,187.781528seconds CPU,814072KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.
