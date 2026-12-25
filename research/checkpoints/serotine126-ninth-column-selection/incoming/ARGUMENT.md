# SAME-history incoming ninth-column bound

## Result 和 scope

The new source variant preserves all twelve previous public theorems, their complete bodies 和 full types. It appends two endpoints in `OuterSevenFourNineNineNineSixthProfile`:

- `six_step_head749_nine_nine_ninth_le_eleven`, with the original six arguments.
- `actual196_head749_nine_nine_ninth_le_eleven`, with the original eight arguments, including only `3 ≤ t` as the time premise.

Each result has the same three conclusion-side guards: the SAME target row Q has fourth coefficient 9, fifth coefficient 9, 和 upper cut at width minus 6 equal to 1. The new conclusion is `Q 8 ≤ 11`. Index 8 is the ninth coefficient.

The source is paired at `66aeb4616fbd206ead303cf465fdd394e547cfc7`. Both complete source/audit readbacks match. Independent source review 和 native compile/replay/audit of this variant remain pending.

## Exact inherited boundary

The baseline pair is `3b25e59885d5faf0170301d7fbc246984c91bbab`, documented at `4dfdb621069da98d2c4d12ed19c6a54fd7a7ef3b`. Its genuine complete root review is `0d6b0d305fe144ba49faf2d02eb7d10bd8a20157`. No previous source file is overwritten.

The old private four-step theorem becomes a small projection from the strengthened private theorem. Its old full type is unchanged, so every existing public body remains exactly the same. The large argument occurs once. Sixty other private theorem bodies remain byte-identical. The full previous 7,593-byte audit is retained as an exact prefix.

The earlier argument already supplies the actual sequence P → S → V → R → Q, its changing widths, the growing V → R edge 和 the nongrowing R → Q edge. In the upper-sixth branch it gives:

```text
V6 = 13, lowV7 = 1,
R6 = 4, R7 = 9, lowR7 = 0,
upperR8 = 1, Q6 = Q7 = 9.
```

Here `upperA j = carry A (widthA - j)` 和 `lowA j = carry A j`. Every cut belongs to its named physical row. These are inherited equalities from the same derivation, never independently selected bits.

## New correlated incoming implication

Set `x = V7`, `b = upperV7`, `e = upperV8`. The actual V cut 和 growing seventh emission are:

```text
(x + e) / 10 = b
9 = (x + 1) % 10 + (13 + b) % 10
x ≤ 18, b ≤ 1, e ≤ 1.
```

The new small lemma proves the correlated alternatives `(x,b)=(5,0)` or `(14,1)`. For b=0 the cut bounds x by 9 和 the emission requires x=5. For b=1 the same cut gives the high quotient, while the emission requires x=14. The proof uses symbolic division/remainder identities.

The next actual growing emission is

```text
R8 = (V8 + (V7 + 1) / 10) % 10 + (V7 + upperV8) % 10.
```

The first remainder is at most 9. If V7=5, the second is at most 6; if V7=14, it is at most 5. Therefore `R8 ≤ 15`. No bound on V8 stronger than the general remainder bound is used.

Since R7=9 和 lowR7=0, the actual recursive low cut gives lowR8=0. The retained upperR8=1 和 the actual eighth transition give

```text
(R8 + upperR9) / 10 = 1
Q8 = R8 % 10 + (R8 + upperR9) % 10.
```

With R8≤15 和 upperR9≤1, the nongrowing output is at most 11. If R8≤9, the high cut forces R8=9 和 upperR9=1, giving Q8=9. Otherwise R8 lies between 10 和 15, 和 the two remainders total at most 11.

These three scalar deductions are isolated from the concrete iterPairs context. The physical core invokes them using the actual V/R cuts 和 emissions already in scope.

## Interior bounds 和 actual-time transport

The inherited core derives V 和 S widths at least 9. It therefore applies the V emission at index 8 within V's actual width. R is the actual growing successor, so its index 8 is also interior. No finite-column formula is applied beyond its fit bound.

The canonical endpoint keeps `3 ≤ t`. The existing `actual_head749_fifth_nine_room` derives six-ancestor room from the SAME head 和 fifth data. The proof chooses a canonical representation of the actual orbit at t−6, uses orbit_add 和 iterPairs_representation, then obtains exact equality with the supplied canonical target using canonical_columns_agree. carry_congr_upto transports the supplied upper-sixth cut.

For the target index 8, the existing sixth-one fact gives width at least 8. Existing Q7=9 excludes width 8: admissible symmetry would identify Q0=7 with Q7=9. Thus the target width is at least 9. This width is derived inside the proof.

## Exact source changes 和 verification level

SOURCE_DELTA.json records two whole-source substitutions 和 the four smaller substitutions in the strengthened private core. Both directions reconstruct every byte. It includes the full new helper proofs, the original-type adapter, both new public bodies, 和 the audit append. API_BINDINGS.json contains all fourteen full types 和 their matching expanded audits.

The author executed 116 text/API/delta checks. These checks do not establish Lean acceptance. No Lean command, candidate evaluation, original log request, artifact request, payload read, original-byte validator, or accepted-proof replay was performed.

The qualified GrowingNineUpperCutBoundary source has original native acceptance reported in the genuine root dependency record. The stronger bound385c still has source/API review with native pending. Both statuses remain distinct from this new source variant.

The companion forward ninth support can consume a SAME-row bound of 11 to select 9. This packet supplies the bound only; canonical composition remains separately owned by root.
