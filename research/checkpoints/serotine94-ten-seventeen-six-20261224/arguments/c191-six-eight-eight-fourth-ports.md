# SixEightEightFourthPorts: correlated fourth-column restriction

Status: SOURCE_ONLY_NOT_RUN. This module is separate from every already selected native cohort, including fixed49. It has one public endpoint with five explicit inputs. It does not add an actual-history constructor, a caller clock, a new finite lookup, or a native acceptance claim.

## Exact interface and retained scope

The theorem `six_eight_eight_fourth_ports` takes the same input function `p`, its width `L`, the complete selected `SixEightFourEightLateCover p L`, the emitted-third equation `nextColumns p L 2 = 8`, and the emitted-fourth disjunction `9 or 10 or 14`. The entire late cover is the first conjunct of its result.

The late cover already retains admissibility, the complete generic incoming cover, exact accepted three-column membership, the growing case, and the conditional second-column restriction. The new theorem does not replace that record. Its third-eight premise rules out only the source-third2 and source-third11 arms, because both emit third4. It preserves the source-third6 and source-third15 arms with all three relevant carry correlations. In particular, source-third6 retains the old late implication fixing source-second11; source-third15 retains the old second2/11 choice and its carry bit.

All indices in this packet are zero based. Thus `p 2` is the source third column and `p 3` is the source fourth column. The output is always the literal `nextColumns p L` of the same source; no unrelated existential witness is introduced.

## Fit chronology

The old cover gives only `3 <= L`, so an ordinary source-column3 call cannot be made immediately. The proof first uses the growing mode and the public symmetry theorem for `columnSum`.

If `L = 3`, the growing output is `columnSum (extended p L) (L + 1)` of width4. Its output column0 equals output column3. The retained output head is6, while the supplied output fourth is9,10,or14. This contradiction yields `4 <= L`.

Only after that derivation does the public proof apply `folded_carry_transition` and `folded_emission_overflow` at source index3, and `folded_delay_update` at index2. No output admissibility assumption is added: the first fit argument uses the general symmetry of the explicitly defined column sum.

## Exact fitted equations

Write

- `M = p 3`;
- `v = carry p 3`;
- `a = carry p (L - 3)`;
- `b = carry p (L - 4)`;
- `ell = carry p 4`;
- `out = nextColumns p L 3`.

The selected third-eight source arms give `p 2 = 6 + 9*v`, with `v = 0 or 1`. Admissibility and the retained growing cover supply `M <= 18` and the bit bounds for `v,a,b`.

The fitted public carry and emission equations are

```text
ell = (M + v) / 10
a   = (M + b) / 10
out = (M + v) % 10 + (6 + 9*v + a) % 10.
```

The theorem retains both quotient equations and the full emission equation, as well as the bit bounds. In particular, the reflected fourth bit `b` is not chosen by convenience.

## Scalar implication

The private scalar helper is a new bounded arithmetic implication over the displayed equations. It does not reprove the accepted incoming classification or a product invariant.

Both `ell` and `a` are bits. If they differ, the quotient thresholds force `M = 9`. The case `ell = 1, a = 0` then has `v = 1` and emits5. The case `ell = 0, a = 1` has `v = 0` and emits16. Neither output belongs to the supplied set `{9,10,14}`. Hence `ell = a`.

For either value of `v`, the exact remainder identity is

```text
M + 6 + a = out + 10*ell.
```

Substituting `ell = a` gives the three complete conditional fourth-input rows.

| Emitted fourth | Reflected third a=0 | Reflected third a=1 | Fourth low carry |
|---|---:|---:|---|
| 9 | source fourth3 | source fourth12 | a |
| 10 | source fourth4 | source fourth13 | a |
| 14 | source fourth8 | source fourth17 | a |

The table is an algebraic presentation of the proved disjunction, not a new census or a claim that every row has a whole-word or original-orbit realization. Both source-third6 and source-third15 remain subject to the entire old cover. The reflected fourth carry stays bounded and retains its exact quotient relationship.

## Lean proof organization and public audit

The source uses two small private lemmas: one width-fit proof and one scalar proof. The scalar proof splits only the two supplied carry bits and the three supplied output values, then uses ordinary `omega`. It does not synthesize a large finite `Decidable` instance. The public proof derives the ordinary fit before its carry and emission applications, retains a copy of the parent, and returns the complete parent first.

The full5 audit imports the new module, states the entire five-input theorem type literally, applies the qualified theorem to `p L cover hthird hfourth` in that order, and issues its qualified axiom query. The source and audit keep `autoImplicit false` and `Elab.async false`; they introduce no resource increase, native decision tactic, axiom, suppressed warning, or admitted proof.

## Provenance and verification boundary

The selected parent is `SixEightFourEightIncoming` source f67b2e5d3e93992bc0e4c8e3339d08e69df0318e, retained in contract bda76ea9bda7261e3c72fbc59c8b927ea5355ba0 and independently reviewed by c2c896e67ff2faafe569b5e02039731d047b3b99. Its six positive and four negative original tree queries are reused unchanged. This packet performs no new tree search.

All carry and emission applications use public declarations from the exact accepted `LychrelDigitSums` source 8a865176625283648a8a20dd2411ed77670eb0a2. This packet records the complete called interfaces and the exact source pin; it does not replay any accepted proof.

The new module and its full5 audit are source-only. Static source checks and algebraic review are recorded separately from independent review and native execution, both of which remain pending for this new endpoint. PI's actual u-to-w transport and root's next head15 incoming classifier are distinct modules.
