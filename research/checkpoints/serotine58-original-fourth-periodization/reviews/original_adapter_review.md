# Independent review: original fourth-stream periodization adapter

Status: **STATIC SEMANTIC / INTERFACE REVIEW PASS, after namespace repair.** No compiler, kernel replay, imported axiom audit, solver, or mathematical census was run by this reviewer. This review does not establish Lean acceptance.

## Exact reviewed source identities

| Source | SHA256 | Bytes |
| --- | --- | ---: |
| OriginalFourthPeriodization.lean | a2d61204bafff859c1f72cf29afe34148ea2c04b89161acc4e49be091b1e7cbf | 9696 |
| NineteenPeriodization.lean | a3a642b573770b2c17f1dff3bf3a2ed0b3ced8dad424bb899a8f07c816a4b8ca | 3830 |
| Original CoherentFourthStream.lean | 5e3cd923079a59a0fa8455671d5abb9c4d4b68bf22765d761782fb90775bd9a7 | 12111 |
| Original FourthTail.lean | 8b5bbbd487ddc98cbe17dd768f842a30e1f7ffd0f43248a26c8bc21e58d96d80 | 10288 |
| Reused OddCutMemory.lean | a6684ccf98df579bfdba105cd81c22bf5e6fbabcbd1d0ad28e50564072c504d0 | 1135 |

Original adapter location: `/tmp/p196-r58-la2tsyro/work/P196/UniformSixRelaxationProbe/OriginalFourthPeriodization.lean`.
Generic theorem location: `/workspace/scratch/6c01021eb5e1/work/NineteenPeriodization.lean`.
Original dependencies were read directly from `/tmp/p196-r58-la2tsyro/work/deps/`, including the complete FourTailStep declaration. The earlier review's standalone-FourthTail source limitation is therefore resolved for this exact new review.

Ownership: researcher58's original specialization/clock alignment/finite physical consumer only. Researcher62 owns the generic repeated-index, segment repetition, 和 NineteenPeriodization statements. No duplicate generic proof was produced here.

## Concrete issue found 和 resolved

The first inspected adapter opened only `N76UniformLeftTemporal` 和 `CoherentFourthStream`, leaving the physical endpoint's bare `Fields`, `origin`, 和 `sixValue` names unresolved. The implementing researcher repaired the opens before the final hash above was recorded.

The repaired source now opens `N76UniformTwoCap`, `N76UniformCapGluing`, 和 `SpatialFourRigidity.PeriodFree`. Exact dependency declarations confirm:

- `origin`: namespace N76UniformTwoCap, file UniformTwoCap/Geometry.lean.
- `sixValue`: namespace N76UniformCapGluing, file UniformCapGluing/SixChecker.lean.
- `Fields.Laws`, `Fields.column`, 和 `Fields.inlet`: namespace SpatialFourRigidity.PeriodFree.Fields.
- `FourTailStep`: namespace N76UniformLeftTemporal, file UniformCapLeftTailDynamics/FourthTail.lean.

No remaining namespace mismatch was found in the repaired source. Imported modules' internal open commands were not treated as transitive opens.

## Original predicate correspondence

`PortBound` preserves the exact coefficient/inlet bounds 和 quotient orientation `b=(v+k)/10` from CoherentFourthUpTo. `OriginalEdge` preserves one shared n,j witness satisfying the bounds, the exact source inlet quotient, 和 unchanged `FourTailStep (decide (t%2=0)) false`. The target inlet remains in the complete port stream, while FourTailStep itself refers only to the target fourth coefficient 和 three visible target coefficients. `OriginalGuard` preserves both original implications, with the odd-time restriction supplied outside the predicate exactly as in the original source.

`original_infinite_up_to` consistently uses the SAME pair stream for all finite horizons. It removes only unused finite bounds from an all-time hypothesis. No new edge or terminal assumption is inserted.

## Sampling 和 generic API binding

Every sample s+12*i, i<=19, lies within the original horizon by s+228<=T. The observation hypothesis fixes b at all sampled phases. `OddCutMemory.pair_code_bound` receives its equality premise in the correct direction; the injectivity lemma receives the actual binary inlet bounds at both sampled times.

The supplied generic predicates are exactly:

```text
P r p = PortBound (b r) p
R r p q = OriginalEdge u w z x r p q
G r p q e = OriginalGuard p q e
```

The generic edge predicate takes the phase r=t%12. `edge_at_phase` transports both the current observations 和 the three next-time observations, while preserving `(t%12)%2=t%2`. This matters at phase11→0; `observation_next` handles that boundary explicitly. The generic guard's phase argument is intentionally ignored because the generic API separately retains the exact absolute odd-time condition.

The original complete suffix supplies states through s+228, edges strictly below that endpoint, 和 guards whose final row is at most that endpoint. These quantifiers match the currently inspected NineteenPeriodization signature exactly.

## Clock-reset step

The generic output g is indexed relative to the odd start s: its phase at relative t is `(s+t)%12`, with odd guards selected by `(s+t)%2`.

The adapter chooses `offset=12-s%12` 和 `p(t)=g(t+offset)`. Since s%12<12, the subtraction is exact. The shift satisfies:

```text
(s+(t+offset))%12 = t%12
(s+(t+offset))%2  = t%2
```

Therefore the output uses the original origin-zero clock without changing any original relation. The shift is forward inside an already infinite abstract g, so it does not require a predecessor-existence theorem or any missing finite source rows. Period12*d is preserved by translation.

The edge proof normalizes both `g(t+offset+1)` 和 `p(t+1)`. The guard proof similarly retains the next two shared states. The source calls the correct direction of `edge_at_phase` in both input transport 和 output clock restoration. No parity reset or terminal-row omission was found.

The caller does not re-prove the generic seam lemma. That dependency must independently establish its last-edge 和 last-odd-guard obligations; this review checks the exact hypotheses passed to it.

## Concrete 229-horizon equivalence

`coherent229_iff_bounded_periodic` instantiates s=1, T=229, hence the complete odd-cut228-edge window is present. The forward implication yields some positive d<=19. The converse simply restricts the original infinite pair stream to229. Neither direction promises that the newly extracted periodic witness extends the particular supplied finite hidden stream.

The theorem does not claim minimal/primitive period, a particular hidden period12, or physical realization. Its mathematically meaningful content is an equivalence for the unchanged abstract original fourth relation under the fixed twelve-phase observations.

## Finite observation replacement 和 physical consumer

`coherent_congr_prefix` replaces all five observations at every t<=T. On an edge at t<T, the proof also fetches the equality at t+1<=T for target w,z,x. It preserves the SAME original v,k streams 和 all original odd guards. It does not assume observational equality outside the finite horizon.

`fields_fixed_observation_periodizes` retains the original physical extractor's exact premises:

- Fields.Laws E M (T+1), including the extra bounded terminal source row.
- K+5<M.
- Every origin margin `origin t+3<=K` through t<=T.
- Both uniform physical columns K+3 和 K+4 through t<=T.
- An independent periodic observed trace matching the five actual observations only through t<=T.

The complete original physical extraction is used before finite prefix transport. No all-time periodicity is imposed on the actual physical columns, no moving-origin premise is propagated indefinitely, 和 no physical fifth-stream evolution is inferred. The conclusion is correctly restricted to an abstract original infinite port stream for the independent observations.

## Minor documentation clarification

The docstring says the output witness “may differ from the input outside the extracted closed segment.” The formal statement makes no corresponding-time agreement claim even inside that segment; the final phase-alignment translation can rotate by whole observed periods. For maximum precision, describe the result as a new periodic abstract witness obtained from a phase-aligned repetition, without suggesting preservation of the input at specified absolute times. This is a documentation clarification, not a defect in the theorem's formal statement or the checked argument.

## Final review boundary

No additional mathematical or Lean-interface defect was identified in the repaired source at the recorded hash. Tactic elaboration, actual accepted dependency identities, strict compilation, same-object official replay, 和 imported endpoint audits remain separate gates. The generic source was reviewed at the signature recorded above; a changed signature requires a renewed interface check.
