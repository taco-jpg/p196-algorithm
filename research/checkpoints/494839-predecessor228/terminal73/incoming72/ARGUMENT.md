# Terminal73IncomingPair: exact source-only argument

## Result and hypotheses

For the SAME `capsB width rows = true`, base `b = 0 or 80 or 160`, and `3 ≤ width`, the proposed source derives:
- the actual phase73 pair is `[11,12]`;
- its actual depth2 omitted-suffix inlet is1;
- its actual triple is one of `[11,12,x]`,11≤x≤18.

The existing fifteen-triple certificate and two-cell/inlet theorems are reused unchanged. The seven second17 triples are removed by the preceding actual phase72 edge. No conclusion about depth3 inlets beyond existing suppliers is added.

## New finite statement

`finite72_no17` quantifies x,y:Fin19 and c:Fin2 and states
`partialEdgeB 72 [7,x.val,y.val] [11,17] c.val = false`.
Its exact finite universe has19*19*2=722 assignments. The Lean proof is ordinary `decide`; neither this proof nor an external evaluator has been invoked. There is no new trajectory result or claimed 722-case execution receipt.

The arithmetic reason can be checked directly from Spec. At72, the head is7, the entering low carry is1, and the moving edge consumes the raw first cell. Put h2=(y+c)/10 and h1=(x+h2)/10. Since y≤18 and c≤1, h2≤1; similarly h1≤1. The first retained output is
`x % 10 + 7 + h1`.
Equality to11, with x≤18, forces x=4 or13. For x=4 the next retained output is
`y % 10 + 4 + h2 ≤ 14`.
For x=13 it is
`(y+1) % 10 + 3 + h2 ≤ 13`.
It therefore cannot be17. This argument retains the exact physical prefix predicate; it does not replace actual carries by a selected branch.

## SAME-row lift

Accepted `caps_late_partial_edge` is applied at s72,k3. Its source is `rows[b+72].take3`, its target is `rows[b+73].take2`, and its inlet is exactly
`(norm (rows[b+72].drop3).reverse (scalarCarry (b+72))).2`.
The target depth is3-advance72=2. No row at another base is identified.

Accepted `caps_late_head_guard` and the exact definition `headDomain72=[7]` supply the source head. `caps_head_data.source_length` gives source length=width, so width≥3 supplies all three coefficients. The full partial-edge conjunction supplies both coefficient bounds and the actual inlet bound. The finite statement then excludes the same actual target pair[11,17].

The existing exact `caps_pair73_exact` disjunction selects[11,12]. The existing `caps_inlet73` implication supplies the SAME actual depth2 inlet1. The old fifteen-triple list is filtered only by its first two entries; `List.take_take` joins this pair to the actual three-cell prefix.

## Source and proof status

Nine own declarations, nineteen complete called/basis declarations, nine full API source texts, six print selectors. The full prior28-module source cone is retained as metadata; adding this leaf gives29 modules, with the existing three pending Terminal73 suppliers and25 inherited original objects. Their raw/custody qualifications are not reassessed or upgraded. The external three-source native cohort is unchanged.

All221 author source/API/interval/inverse checks pass. Source is uncompiled. The first draft's `rw [List.take_take]; rfl` was conservatively shortened to one `simp only [List.take_take]` before any native action, avoiding a possible redundant-goal error. Both exact source versions and the whole one-region inverse are retained. This is a source-inferred correction, not an observed compiler failure.

No physical predicate, guard evaluator, original query, saved lower-depth path, native source, workflow, or original endpoint was invoked. The original133 and original38 results remain closed. P196 and W20cap remain unresolved.
