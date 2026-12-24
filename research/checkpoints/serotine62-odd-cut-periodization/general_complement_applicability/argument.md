# General H/m complement: physical 和 cap applicability boundary

Status: bounded source/API investigation. Existing accepted proofs are reused; no new Lean module, numerical search, native proof execution, or research direction was created. Current clock normalization source c5d7ba81 was reported successful by the parent; this investigation does not independently certify that run.

## Result

No currently supplied unresolved SAME-cap or physical obligation is discharged by `three_tail_complement` alone. A directly relevant root constraint is already an accepted theorem: coefficient complement changes the initial carry to its complement. The actual eight-row physical obstruction also needs a shared deeper cone, beyond the local three-tail relation.

The useful existing APIs are recorded below. No additional stationary wrapper is needed.

## 1. An existing root obstruction already settles the carry issue

Accepted `P196.PaperCarryCentralizer.Words` (source SHA256 `74871f299d5be24065c763ed3094202999719303388104f0b016ec920a840e6a`, blob `993b4b34aebb799461a510e79fa03044abb1c6e9`) supplies:

```lean
theorem norm_complement {b : Nat} (hb : 2 ≤ b) (P : List Nat) (c : Nat)
    (hP : ∀ p ∈ P, p ≤ 2 * b - 2) (hc : c ≤ 1) :
    norm b (P.map (fun p => 2 * b - 2 - p)) (1 - c) =
      ((norm b P c).1.map (fun d => b - 1 - d),
       1 - (norm b P c).2)

theorem complement_requires_one_at_root {b : Nat} (hb : 2 ≤ b)
    {d k : Nat → Nat}
    (h : Intertwines b (fun p => 2 * b - 2 - p) d k) :
    k 0 = 1
```

At base 10, the full-word transformation requires input carry `1-c`. In particular it does not preserve a prescribed root-zero input carry. This is an existing proved boundary, not a missing arithmetic lemma or a new obstruction claimed here.

The exact accepted cap frame at phase 7 has `f7.lowIn = 0` 和 `f7.targetLeft = [17]`, with `tableFrame 7 = f7`. The cap's original low port therefore cannot simply be retained when applying `norm_complement` to its coefficient word. The current local complement theorem transforms the local inlet 和 coefficients but supplies no theorem about the full original `Accept (leftFrame f ...)` predicate, its fixed border words, or its actual guard branches. A valid SAME-cap application would need those original boundary hypotheses to be established for the selected source 和 target. The inspected interfaces do not supply them. Exact frame bindings are preserved in the prior applicability checkpoint (`source_index.json` under `PhysicalVisibleReturnApplicability`).

## 2. Physical scalar complement already exists

Accepted `N76UniformTwoCap` in `P196.UniformTwoCap.Physical` (source SHA256 `15221e45dfd0db0abbc25c78ab8541c83675a1b3b4bd35b419cd5d7bffeadf18`, blob `ccf4b9dc7a54dc1d2d37b4c727efb48c786699ad`) already defines:

```lean
twistedP Q flip t c = if flip then 18-physicalP Q t c else physicalP Q t c
twistedA Q flip t c = if flip then 1-physicalA Q t c else physicalA Q t c
twistedB Q flip t c = if flip then 1-physicalB Q t c else physicalB Q t c
```

Public `twisted_low_bit`, `twisted_high_bit`, `twisted_low_interval`, `twisted_high_interval`, 和 `twisted_transition` retain the original source Q, width bounds, 和 absolute origin/transition margins. They are algebraic statements about transformed Int-valued observations of the SAME original stream.

The source explicitly makes no complemented physical acceptance assertion. None of these APIs constructs an `E' : Nat → MWEdge` or proves `Fields.Laws E' M T`. The current H/m complement does not add such a construction. Reproving these scalar dual identities would duplicate accepted work.

## 3. Exact public physical obstruction 和 the deeper shared cone

Accepted `ReturnedFifthPhysicalSeparation` is permanently bound by checkpoint `56a619e184b55d9973537b47d21ba16fc9a442ac`, source SHA256 `52ad0c8503a712008c25624b67c184fc3410f2dfa2bae0ef1c5c81cdd399a106`, blob `784bf173ffbd429a09f87effc1034da7981e13a7`. Its accepted handoff records run 51668098733 和 the emitted object `d622775537e8d3ab8c3e955d4a39d8e00fd93cdee2fd796e88b5fc1a29d587f9`. Its historical source-only comment is superseded by that accepted handoff.

It reuses `EvenEightSixteenLowOne.no_even_eight_sixteen_seven`, source blob `8643cf6cbf41ffd51addd708701c7b4b6f3ecdcb`. The exact public contract requires:

```text
Fields.Laws E M T; t+7≤T; c+2<M; t%2=0;
∀u∈[t,t+7], origin u+5≤c;
column E (t+i) (c-1), i=0..7 = [8,16,14,9,0,0,0,7];
inlet E (t+i) (c-1), i=1..6 = [1,0,1,0,0,0].
Conclusion: False.
```

The first 和 final observed inlets are unrestricted. Public `first228_no_even_eight_sixteen_seven` already supplies the corresponding original-Q specialization through `First228Fields.first228_column_laws`.

The source's private A/L/H arguments use the SAME deeper fields `A i d = column E (t+i) (c-d)`, with their low/high recurrences 和 time updates. Deeper terms reach `c-5`. These are not independently selected hidden rows. The generic `depth_low_one_interval` 和 related depth lemmas are private; the public physical theorem above takes actual `Fields.Laws`.

`three_tail_complement` preserves the supplied local relation, including H 和 m. It does not establish this deeper cone, identify the observed eight-row pattern on an original cap, or make a complemented stream satisfy the public theorem's actual-field hypothesis. The accepted separation already excludes the original displayed physical prefix; no additional theorem is needed for that original prefix.

## 4. The accepted reference-wave predecessor has different premises

Accepted `SpatialFourRigidity.PeriodFree.Physical.physical_predecessor` (source SHA256 `bcfd9e8c2946c2ccf3c074b00f5e1aed730765a814c9da14e943fa8030f27324`, blob `4852dac073fb665b235a689ee121d59dd221ea70`) assumes:

```lean
(h : Fields.Laws E M T) (r t c : Nat)
(hT : t+7≤T) (hc : c+2<M)
(ho : ∀ u, t≤u → u≤t+7 → origin u+2≤c)
(hb : ∀ u, t≤u → u≤t+7 →
  Fields.column E u (c+1)=reference r u (c+1) ∧
  Fields.column E u (c+2)=reference r u (c+2))
```

和 concludes `Fields.column E (t+3) c = reference r (t+3) c`. Its public `actual_valid` 和 `actual_edge` use actual fields 和 the same two reference columns. The local H/m complement supplies neither those reference equalities nor a replacement Fields.Laws premise. This existing propagation theorem therefore does not independently close the missing cap realization.

## Precise unresolved interface, not a new direction

The absent input is a certificate on the SAME original cap/field establishing the required full-frame boundary ports/guards or the actual fixed-column deeper cone 和 observed pattern. A theorem on abstract complemented ThreeTailStep data is weaker than either certificate. For a root-zero normalizer, the accepted Words theorem already explains why a naive same-root complement transport fails.

No owned current cap-root obligation with such a supplied certificate was identified. The parent explicitly reported no current cap-root pointer beyond the recorded applicability gap. The accepted obstruction's source attribution is d13 (run 51653789317, receipt prefix 1254143c); accepted Words reuse came through Serotine68's carrier `9becd60df979a3f26b9de7aad42f02224b22d2ac`. These historical attributions are not treated as fresh ownership claims.

## Search 和 verification qualification

Existing local intakes 和 the exact 391-context map were checked first. The map contains PeriodFree.Fields 和 PeriodFree.Physical, with no additional PeriodFree cone module. The parent-provided accepted separation locator then yielded the exact obstruction source. Three default-branch code searches returned no hits, including the positive-control query `EvenEightSixteenLowOne`; those search results therefore do NOT establish repository-wide absence of another dual theorem.

The documented conclusion is limited to the exact interfaces inspected. Existing positive dual results were found 和 reused. No whole-field complement theorem, new cap impossibility result, or P196 resolution is asserted.
