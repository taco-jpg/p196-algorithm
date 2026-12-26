# Corrected ThirteenSixteen actual predecessor profiles

## Result 和 scope

This source supplies two necessary profiles for a single canonical original196 row with first three folded coefficients `[13,16,1+9*f]`, where `f ≤ 1` 和 `W ≥ 5`. The first endpoint assumes `k ≥ 3`; the second assumes `k ≥ 4`.

The proposed exclusion is not established. A valid local nine-wrap arm survives the third inverse step. The source retains that arm, then uses the accepted Global theorem on the same canonical witness. The resulting fourth inverse step grows forward to the third predecessor, so its earlier width is `W−1`.

All times below refer to the same original orbit. Low cuts are `carry q i`, for `i=0,1,2,3`. Reflected cuts are `carry q (L−i)` on the same row.

| Row | Actual time | Width | First three coefficients | Low cuts | Reflected cuts | Forward transition |
|---|---:|---:|---|---|---|---|
| Target | `k` | `W` | `[13,16,1+9*f]` | Unspecified | Unspecified | — |
| P | `k−1` | `W` | `[6,18,4*f]` | `[0,0,1,0]` | `[0,1,0,f]` | Nongrowing to target |
| Q | `k−2` | `W` | `[3,9,2*f]` | `[0,0,0,0]` | `[0,0,0,0]` | Nongrowing to P |
| R | `k−3` | `W` | `[1,9,10+f]` | `[0,0,0,1]` | `[0,1,1,0]` | Nongrowing to Q |
| S | `k−4` | `W−1` | `[10,8+9*a,2+f+9*b]` | `[0,1,a,b]` | `[1,a,b,c]` | Growing to R |

The fourth row is present only in the second endpoint. Its bits are actual carries: `a=carry S 2`, `b=carry S 3`, `c=carry S ((W−1)−3)`. The reflected list also identifies `a` with depth one 和 `b` with depth two. Each bit is bounded by one. No bit is selected without its actual scalar/carry supplier.

Both statements retain canonical digit witnesses, admissibility, exact next widths, 和 equality of every output column in the target width. The second retains the entire three-predecessor conclusion before appending S.

## Three nongrowing transitions

A growing outer coefficient is at most ten. Therefore the target outer thirteen forces its immediate predecessor to be nongrowing. The successive actual `NgCell` relations give the first P prefix 和 its cuts.

A growing predecessor of outer six has outer coefficient fifteen with low carry one. Its next emitted coefficient is at most fifteen, so it cannot produce P's second coefficient eighteen. The nongrowing cells then give Q.

A growing predecessor of outer three has outer coefficient twelve with low carry one. Its second output nine forces its next coefficient `6+9*z`, where `z` is the same actual reflected carry at depth one. The next delayed contribution is at least five. It cannot produce Q's third output `2*f ≤ 2`. Thus the third inverse transition is also nongrowing.

## The retained wrap arm

The third nongrowing inversion yields the complete local profile

```text
[1, 9+5*b, 10+f-b]
low       [0,0,b,1]
reflected [0,1,1,b]
b = carry R 2 ≤ 1
```

For `b=0`, this is `[1,9,10+f]`; for `b=1`, it is `[1,14,9+f]`. The old proposed single-arm inference omitted `b=0`.

The private theorem `retained_last_nine_wrap_cases` uses ordinary kernel `decide` to state the exact scalar cells:

- `NgCell 9 0 1 9 0 1`;
- `NgCell 10 0 1 0 1 0` for `f=0`;
- `NgCell 11 0 1 2 1 0` for `f=1`.

These cells refute the omitted local-arm inference. They do not certify a complete admissible word or an actual original196 occurrence.

The accepted public theorem `Actual196OuterOneGlobal.actual196_outer_one_tail` applies to the exact canonical R at time `k−3`. Its first conjunct is `R₁ ≤ 10`. Combined with `R₁=9+5*b`, this gives `b=0`. Global therefore selects the surviving wrap arm. It does not close the branch.

## Fourth growing transition

For positive time `k−3`, the canonical predecessor interface gives S. The accepted OuterOne private proof `nongrowing_impossible` excludes a nongrowing image with outer coefficient one. Its body is copied verbatim with explicit provenance. The accepted public tail APIs do not export this particular incoming growth/head witness, so no stronger public API is presumed.

The copied `growing_outer_one_scalar` gives S's outer coefficient ten 和 low carry one. Actual reflected carry transitions at columns one 和 two are then paired with the growing emission equations. They give

```text
S₁ = 8+9*a,       low₂ = a = reflected₁
S₂ = 2+f+9*b,     low₃ = b = reflected₂
reflected₃ = c ≤ 1
```

The terminal carry is one. The actual width equation therefore gives `L+1=W`, hence `L=W−1`. The original `W ≥ 5` ensures `L ≥ 4`, exactly the range needed for these column equations. The time identity `(k−3)−1=k−4` is explicit.

## Exact reuse 和 verification status

Nineteen private declarations are copied byte-for-byte from the pinned donor sources. Three come from accepted OuterOne. The remainder come from pinned source-reviewed donors; their own native-pending status is retained. They are source reuse, not new mathematical credit.

The only direct imports are accepted Foundation 和 accepted Actual196OuterOneGlobal. The latter imports accepted OuterOneThreeColumnImage. Their saved original source/object/receipt locators are recorded in `REUSE_AND_DEPENDENCY_BINDINGS.json`. No original payload was read, no original proof module was rebuilt or replayed, 和 no archive/intake validator was invoked.

The new module has 61 executed author source/API checks with zero failures. Separately, 1,330 bounded assignments checked only nine new scalar candidate implications; zero diagnostic counterexamples remained. These diagnostics are not native Lean acceptance or a whole-history enumeration. The ordinary `decide` counterexample is part of the new uncompiled source.

The author scanner initially rejected the legitimate generic variable `n` in the copied canonical-uniqueness helper. Its exact correction is recorded; it did not change source or audit. The final orbit-base check is nonvacuous 和 checks all 23 literal original196 orbit applications.

The source 和 full imported audit are published at `63bcee8323c8eceb726453f118ccf333cb87cbbe`, with complete exact readbacks. Independent review 和 native compilation remain pending. The frozen six-module/full-twelve cohort is unchanged.
