# Static binding review: fourth-to-fifth-column contradiction

## Result 和 scope

**No missing binding, width, or reflected-overlap hypothesis was found in
the inspected conditional proof.** This is a source-level mathematical
review, not Lean acceptance. Researcher94 retains implementation 和 native
verification ownership. No source modification, duplicate formalization,
native proof process, or external write was performed.

Claim: `p196-peer94-four-column-binding-review89`.
Coordination: Serotine2871; central481/8045482985.

The root supplied the exact upstream revision identifier `593a81f5`. The
reviewed local artifact is `FourColumnCoupling.original.lean.txt`, SHA256:

```text
0e0992de11b8ba369bc6764bbcdd81272c96ddbb3340b3428527aa2b7884bc3f
```

The reviewed public declarations are:

- `Direct196TenSeventeenOne.FourColumnCoupling.iterPairs_five_step_b_branch_fourth`
- `Direct196TenSeventeenOne.FourColumnCoupling.no_iterPairs_five_step_b_branch_future_eight`

The private fourth-column emission helpers 和 the local bindings in the
second declaration were inspected. `preceding_six_eight_nine_fourth` is not
required by this contradiction 和 is outside the review scope. The eighteen
already accepted researcher89 targets at `be4538a9` / run `51664402618` were
not reproved or rechecked.

## Exact conditional contract

The initial B row is the single complete function `q` at width `L`, with
`Admissible L q`. Every later row is the corresponding projection of
`OverflowCarryNormalization.iterPairs q L k`, for k=1 through 5. The
contract includes these actual prefixes:

| Row | Time | Prefix |
| --- | --- | --- |
| B | 0 | (12,16,18) |
| C | 1 | (3,10,16) |
| D | 2 | (7,1,13) |
| E | 3 | (14,3,7) |
| F | 4 | (5,8,10) |
| Q | 5 | (10,17,1) |

The five actual source terminal carries are `1,0,0,1,0`. Two further
premises are explicit:

1. The SAME C row satisfies `C 3 ≠ 9`.
2. The SAME Q row satisfies `Q 3 = 8 ∨ Q 3 = 17`.

These are legitimate assumptions of a conditional exclusion. They are not
proved by the inspected file. Applying the result to a larger P196
argument must supply them for these exact iterPairs states. The accepted
common-tail result can supply the first premise when instantiated on this
C/D/E/F/Q trajectory. The claimed `FutureFourth` producer for the second
premise was not inspected in this review. Neither premise may be replaced
by a fact about an unrelated inverse word or another orbit segment.

The first public declaration forces the actual fourth coefficients to be
`B3,C3,D3,E3,F3,Q3 = 9,8,17,15,13,8`. The second obtains those same facts
directly by invoking the first declaration with the identical arguments.
There is no existential choice of a replacement row between them.

## Binding to the fifth-column equations

The local abbreviations in the exclusion theorem are exact:

```lean
let C := (iterPairs q L 1).2
let NC := (iterPairs q L 1).1
let D := (iterPairs q L 2).2
let ND := (iterPairs q L 2).1
```

The Foundation definition of `iterPairs` makes the next row 和 its width
`(nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)`. Consequently:

- `C i` is definitionally `nextColumns q L i`.
- `D i` is definitionally `nextColumns C NC i`.
- The time-three E row is definitionally `nextColumns D ND`.
- `NC` 和 `ND` are the actual widths carried by these same states.

This validates the bindings `c3out`, `d3out`, `e3out`, the conversion of
`heB4` into an equality about `C 4`, 和 the conversion of `heC4` into
`d4 : D 4 = 18`. No separate width equality or functional-extensionality
assumption is missing. Each C/D carry equation uses that row's own width.

## Equation ledger

Let `rB(j) = carry q (L-j)`, `rC(j) = carry C (NC-j)`, 和
`rD(j) = carry D (ND-j)`. These are abbreviations for actual recursive
carries, not independently selected ports.

| Local fact | Exact source of the implication |
| --- | --- |
| `carry q 3 = 1`, `carry q 4 = 1` | B prefix (12,16,18), followed by B3=9 |
| `rB(3)=0` | B growth fourth emission: `8 = (9+1)%10 + (18+rB(3))%10`, with the actual carry binary |
| `rB(4)=0` | B fourth inward update: `0 = (9+rB(4))/10` |
| `extended q L (L-4)=9` | `folded_delay_update` at index 3, using the same B3 和 rB(4) |
| `C4=(B4+1)%10+9`, hence `C4>=9` | B growth emission at index 4, with that exact delayed digit |
| `rC(4)=0` | C nongrowth fourth emission: `17=(8+1)%10+(8+rC(4))%10`, with the actual carry binary |
| `C4=9`, `rC(5)=0` | C fifth inward update: `0=(C4+rC(5))/10`, combined with `C4>=9` |
| `carry C 4=0` | C3=8 和 the prefix-derived `carry C 3=1` |
| `D4=18` | Actual C nongrowth fifth emission: `(9+0)%10+(9+0)%10` |
| `rD(4)=0` | D nongrowth fourth emission: `15=(17+1)%10+(17+rD(4))%10`, with the actual carry binary |
| Contradiction | D fifth inward update: `0=(18+rD(5))/10` |

The last equality is impossible for any natural-valued `rD(5)`. A bound
on `rD(5)` is unnecessary. Similarly, the inference from `C4>=9` 和
`0=(C4+rC(5))/10` requires only that both quantities are natural numbers.

The decisive delayed digit is at `L-4`, not `L-5`: growth at output index
4 pairs the current low digit with the high digit delayed from input
index 3. The source uses exactly that index.

## Width 5 和 reflected overlap

`DecimalPrefixObstruction.Prefix q L a b c` includes `3<=L`. The imported
`prefix_width_ge_five` combines actual symmetry with `a != c` 和 `b != c`
to exclude widths 3 和 4. Its B, C, 和 D applications therefore establish
`5<=L`, `5<=NC`, 和 `5<=ND` before any fifth-column operation.

These bounds suffice for every `i<width` premise at indices 3 和 4.
No cited Foundation theorem requires an index to lie strictly before the
midpoint or the two ends to remain disjoint.

| At physical width W=5 | Fourth coefficient, i=3 | Fifth coefficient, i=4 |
| --- | --- | --- |
| Reflected coefficient index `W-1-i` | 1 | 0 |
| High inlet | `carry row 1` | `carry row 0` |
| High outlet | `carry row 2` | `carry row 1` |

At this boundary, `W-5=0` is the actual initial carry. Natural subtraction
does not silently replace a missing column: every accessed coefficient
already satisfies `i<W`, 和 the exact subtraction identities used in the
source are valid. The B growth delay at width 5 is `extended q 5 1`, an
ordinary physical digit, with no exterior-index substitution.

Several width-five cases already contradict the forced fourth values
through symmetry. For example, B at width 5 would satisfy B3=B1=16 while
the coupling conclusion gives B3=9. This is an additional inconsistency
within the stated conditional hypotheses; it creates no unhandled case.
The existing proof need not separate it from the uniform contradiction.

## Dependency 和 verification boundary

The inspected Foundation source has the previously accepted SHA256:

```text
ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57
```

Its relevant contracts are `iterPairs`, `folded_carry_transition`,
`folded_emission_no_overflow`, `folded_emission_overflow`, 和
`folded_delay_update`. The imported Prefix source was inspected directly
for `Prefix` 和 `prefix_width_ge_five`.

The inspected Prefix source SHA256 is:

```text
16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da
```

An independent child review specifically checked the width-five overlap
question 和 reached the same conclusion. No logical source change or
stronger width assumption is requested. Compilation, kernel acceptance,
dependency-closure verification, 和 any application to the actual 196 orbit
remain outside this static review. No new Lean theorem was authored.
