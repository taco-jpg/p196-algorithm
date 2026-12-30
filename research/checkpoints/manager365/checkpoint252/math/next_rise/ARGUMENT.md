# Return-to-next-rise continuation

Status: SOURCE_ONLY_UNCOMPILED. No Lean, parser, PREPARE, native process, provider proof, old certificate closure, or finite-state census was invoked. The statements below are implemented Lean source, pending independent source review 和 native verification.

## Exact change 和 SAME context

PulseCore 7596fbbe692607fda0ce658830bda22067a58f82 receives one additive public wrapper, first_rise_or_zero. ReturnCore eb5d2a5da47a5a3128aa4b74034c5da276db11cf receives the return-gap proof 和 a parametric local recurrence certificate. Every old declaration, proof, import, option, 和 query is byte-preserved. ReignitionCore 41e5315435aa54943fa738aade24470a287fd9b2 is unchanged. All Original29 Actual modules 和 caller hypotheses are unchanged; no new Actual endpoint is introduced.

The new SAME-context theorem return_to_next_rise has exactly the same 23 outer arguments as carry_return_transition: S/P/Q/Z/Y/A; K/m/j/r/q/d; Admissible K S; nongrowth carry S K = 0; the SAME S-to-P image equation; FourStepRows; the SAME FirstHighCut; A-nine before j; the original ReignitionRefinement at q; q < d < r; 和 the true fall carry S d = 1, carry S (d+1) = 0. Earlier returns are allowed. The theorem keeps the whole old SourceReturnTransition as its first conjunct.

The unchanged refinement supplies q >= 4, r < m, earliest Y-high at r, 和 Q even before r. Consequently every used row strictly between d 和 r has Y = 9 和 its actual UpperEdge. Admissibility 和 nongrowth yield LowImagePorts on the SAME S/P rows. For d < i <= r, even Q(i-1) yields backCarry P K i = 0 through the existing even_previous_back_zero. The widths remain S/P/Q at K 和 Z/Y/A at K+1. No renewed source-zero band is assumed.

## Precise next-rise relation

NextSourceRiseAt S d a means:
- d < a;
- carry S i = 0 for every d+1 <= i <= a;
- carry S(a+1) = 1.

Thus a is the first rising edge after the return, with the entire intervening zero segment retained.

SourceReturnGapAlternative S r d is:
r <= d+5 OR there is a <= d+5 with a < r 和 NextSourceRiseAt S d a.

The conclusion deliberately keeps the near-exit disjunct. In particular, it does not invent an interior row when r <= d+5. The theorem does not assert a pulse-count bound or m <= j.

## Exact source-zero 和 source-three consequences

If S d = 0 和 d+1 < r, the old successor classification gives S(d+1)=10, P(d+1)=Q(d+1)=0, Z(d+1)=4 和 carry S(d+2)=1. Together with the actual return carry S(d+1)=0, the new theorem proves NextSourceRiseAt S d (d+1). This is an immediate reignition, not a new zero band.

If S d = 3 和 d+2 < r, the old successor classification gives the intermediate row S(d+1)=4, P(d+1)=9, Q(d+1)=18, Z(d+1)=14, carry S(d+2)=0, 和 backCarry S K(d+2)=1. Its next PrefixCut has phase (previousQ,qLow,zLow,zBack)=(18,1,1,0). The actual row at d+2 forces P=Q=0 和 Z=9. LowImagePorts with source carry zero 和 reflected source carry one then forces S(d+2)=10, carry S(d+3)=1 和 backCarry S K(d+3)=0. The next phase is (0,0,1,0). Both zero ports d+1,d+2 are kept, so the result is NextSourceRiseAt S d (d+2).

For S d = 4, both old reflected phase orientations 和 both immediate successor rows remain in the retained SourceReturnTransition. The new theorem supplies the common five-column gap bound. It does not claim an exhaustive exact list of all later rise offsets.

## Symbolic five-zero obstruction

Write B_n = backCarry S K(d+n), 和 C_n = samePrefixCut P Q Z Y K(d+n). Assume for contradiction that carry S is zero at all six ports d+1 through d+6, while the five rows d+1 through d+5 lie strictly before r.

From the literal LowImagePorts cases, zero_band_image_ports proves:
- B_n=1 forces P(d+n)=9 和 B_(n+1)=1;
- B_n=0 with P(d+n)=0 or 2 forces B_(n+1)=0;
- B_n=0 with P(d+n)=7 or 9 forces B_(n+1)=1.

These are consequences of the actual source-image equations, including their carry bounds. They are not imposed as extra caller premises.

Existing successor_phase_rows handles phases 4,14,18. A new symbolic zero_phase_rows closes the two zero phases:
- (0,0,1,0) goes either through P2/Q4/Z4 to phase (4,0,0,0), or through P9/Q18/Z9 to (18,1,1,0);
- (0,0,0,1) forces P9/Q18/Z9 和 phase (18,1,0,1).

The four original return alternatives are then exhausted symbolically:
- S0: B1=1, but the next phase requires P(d+1)=0; the zero-source image requires P9.
- S3: the first next row P9 makes B2=1, while the following phase requires P(d+2)=0.
- S4 with phase (18,1,1,0), B1=0: the next row is P0. The following zero phase either chooses P9, immediately making a later P0 incompatible with reflected source one, or chooses P2 then P0 then P9. The fifth row then requires P0 or P7 while reflected source one requires P9.
- S4 with phase (18,1,0,1), B1=0: the next row is P0 or P7. The P0 route forces P9 和 then an incompatible P0/P7; the P7 route forces P9 和 then an incompatible P0.

This proof uses at most five actual row equations. It does not enumerate the 64-state certificate or repeat a departure projection.

The public first_rise_or_zero wrapper applies the already existing first_fall_or_on to the complementary bit 1-f. It adds no separate search induction. If r>d+5, the wrapper searches the five-edge interval starting at d+1. Its all-zero outcome contradicts five_zero_obstruction; its other outcome gives the exact first next rise a<=d+5<r. If r<=d+5, the result is the preserved boundary disjunct.

## What recurrence still survives

The selected source includes recurrent_local_return_cycle. It parametrizes, without recomputing it, the already frozen BandDriftCore.four_cycle 和 its public witness_prefix_invariants/witness_even_safe evidence. At phases i mod 4 = 0,1,2,3, the source coefficients are [4,10,4,0], P is [9,0,9,0], Q is [18,0,18,0], 和 the two supplied later coefficients Z/Y are 9.

The prefix cuts are the existing 14/22/14/22 cycle. Every phase retains PrefixInvariant, PrefixSafe, even previous Q, previous Q != 9, pBack=0, 和 the exact EarlierEdge source-image 和 carry equations.

A small recursion-uniqueness proof identifies the forward source ports with the true carry of this periodic source function. It uses the existing carry equations at zero 和 successor; it is not a new normalization or closure engine. The resulting true carry ports at 4n+1 through 4n+6 are 0,1,0,0,0,1. Hence every n has a return at d=4n+2 和 NextSourceRiseAt source d (4n+5). The phase2-to-phase3 tuple is exactly an existing ReturnRowCases tuple, 和 phase1-to-phase2 is exactly a ReignitionBeforeRows tuple.

This supplies a parameterized local recurrent pattern, not a finite list of sampled rows. It shows that the used local prefix/source-image equations 和 the individual pulse/gap bounds alone cannot prohibit recurrent pulses.

## Explicit global limitation

The same theorem proves that this fully periodic P has NO FirstHighCut P K 3 m for any K,m: P is always 0 or 9, whereas FirstHighCut.large requires P m >= 10. The periodic cycle therefore does not instantiate the global SAME-context return theorem or the full Original29 antecedent.

The reflected ports in the local cycle have not been identified with the true reflected carries of one finite symmetric source word at widths K 和 K+1. No finite symmetric/canonical realization, original196 ancestry, retained high endpoint, B/G/E/final_low completion, or Original29 counterexample is claimed. In particular, the Admissible definition is not silently replaced by a finite-support condition.

A finite trajectory could repeat this local cycle before taking a later exit. The packet neither rules out nor constructs such a finite symmetric completion. To bound the number of repetitions before r, an additional argument must use the real finite-width reflection/centre closure or other retained global history/endpoint conditions. The existing local data 和 the new gap bound do not supply that argument.

## Audit 和 custody boundary

The selected raw package has 32 full imported examples with 341 explicit outer arguments 和 32 axiom queries. The six new public contracts contribute 46 explicit outer arguments. Definitions are audited by exact Iff.rfl examples; every theorem example keeps its entire supplied statement, including let-bound recurrence functions 和 all quantified conclusions.

The prior term-position documentation-comment issue is retained separately: the full old audit bodies remain immutable; corrected parents 94eba039 和 6616f6a5 change only one documentation-comment opener to an ordinary comment, with complete inverse 779a33fc 和 receipt 5d5584f3. That correction is textual, not a parser/native result. The new audit formatter uses ordinary comments inside terms.

Exact full original/selected source 和 audit bodies are in SOURCE_FORWARD_INVERSE.json. All claims remain SOURCE_ONLY_UNCOMPILED; native axiom results, strict compilation, default replay 和 imported-audit execution are not available for this increment.
