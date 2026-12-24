# Exact-width-four two-state conditional exclusion

**Status: UNCOMPILED source proposal; semantic source review passed.** This package is separate from the frozen SCC recovery allocation 和 the eight-endpoint width-three gate. Native build, official replay 和 imported axiom audit remain pending. This work invoked no Lean, checker, gate controller, graph producer, or numerical census.

## Public endpoint 和 scope

`NeutralNineCap.TransparentFourthTwoStateExclusion.no_width_four_two_state_cycle`

The statement assumes positive `m`, the original `TransparentCycle.Cycle m Q`, exact initial row width four, 和 the explicit alternative `(second,third,fourth)(Q(2*i)) = (4,9,13) or (10,8,8)` for every `i < 2*m`. Its conclusion is `False`. The original cycle retains every actual clock, forward/reverse port condition, neutral-nine wire equation, 和 full closing edge. The statement requires neither initial head zero nor a coefficient bound.

The source contains one public theorem 和 one matching `#print axioms` request. `PUBLIC_API.json` preserves the exact header 和 digest. This is a source candidate; native acceptance is pending.

## Original four-row obstruction applies

The proposed four-row route is valid in the original head-zero lane. Exact width four makes the possible full even rows `A=[0,4,9,13]` 和 `B=[0,10,8,8]`. With actual entry carry one, the original forward normalization exits with one for A 和 zero for B. Every phase-zero row inside the original return has exit clock one, so it must be A. For `m > 1`, this identifies `Q 4 = Q 0`; for `m = 1`, the original closing edge already targets `Q 0`. The uniform identity is `Q (4 % (4*m)) = Q 0`. The value `Q 4` outside the indexed return of `Cycle 1 Q` is not constrained separately.

The accepted `no_four_row_converter` requires exactly the original clock triples `(g,e,c)=(1,1,1),(0,0,0),(1,1,0),(0,0,1)`, with no additional width, prefix, or coefficient-bound premise. The first four edges, with that closing identity, satisfy its required pattern. No exact specialized duplicate was found in the bounded inspection of the owned original sources; this is not a global novelty claim.

## Implemented shorter mass proof

The candidate uses the accepted two-edge mass identity. The original `cycle_even_head_constant` uses the complete cycle 和 positive length to restrict every even head to zero or nine. The accepted length identity preserves width four. Each listed tail has sum 26, so every permitted full even row has sum 26 or 35, both residue 8 modulo 9.

Writing `M_t=(Q t).sum`, the actual first two phases give

```text
(M_1 + 2) % 9 = (2*M_0 + 2) % 9
M_2 % 9       = (2*M_1) % 9.
```

Thus `M_2` has residue `4*M_0` modulo 9. The prescribed profile gives residue 8 for both even rows, whereas `4*8` has residue 5. This supplies the contradiction without a separate full-row-period theorem.

The public header retains the all-even profile premise, although the proof uses it at indices zero 和 one. The full original closing edge remains essential through the accepted even-head theorem. No independent port choice, relaxed transition, assumed shorter return, or SCC-realization premise is introduced.

## Dependencies 和 review

The sole direct import is accepted original `P196.NeutralNineCap.TransparentFourthBinding`, through original FourthLocal 和 ThirdCycle. Neither pending SCC candidates nor the new width-three exceptional-pair proposal is imported. `SOURCE_PINS.json` records selected original hashes 和 the exact private declaration behind `fourthLengths`; it is not a new complete dependency-object audit.

The external relevance review records the valid four-row argument 和 the stronger mass argument. The external source review binds source SHA256 `c5c2de59964ceed86c3b8eaed159ed60f58d1536a9d765692ed5ac31385e8cf5`, the public header, original clocks 和 dependencies. It reports no concrete semantic or unused-declaration-binder issue. Exact review hashes are in `SOURCE_MANIFEST.json`; both reviews distinguish source analysis from native acceptance.

## Limits

This is conditional exclusion of the explicit two-state profile at exact width four. The saved SCC motivated the question but is not a proof premise. The statement does not individually exclude either triple from every cycle, exclude every width-four cycle, justify a smaller global support count, or resolve P196. Extra suffix coefficients can change the mass at greater widths, so the conclusion is not asserted for wider rows.

## Interrupted note write

An earlier creation attempt reported a filesystem write failure during an environment interruption. A later read confirmed that no README existed 和 that the source 和 both review receipts were unchanged. `WRITE_RECOVERY.json` records that observation. No partial source was replaced.
