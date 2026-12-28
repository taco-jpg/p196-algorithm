# Uniform fourteen family obstruction — candidate source

Status: SOURCE_ONLY_UNCOMPILED. Distinct source/API review 和 native compilation remain pending. The accepted outer-one theorem is consumed directly; no accepted proof is rerun.

## Exact target

For any supplied canonical orbit196 row of width at least5, bits a,v,w at most1, prefix [14,2+9a,1+9v,8+9w] implies False. The earlier retained high-oldest family has width at least8, so it meets this width hypothesis without discarding its additional carry/history conditions.

## SAME predecessor route

| Actual target row | Forced SAME predecessor prefix | Low carries 0..4 | Reflected carries L..L-4 |
|---|---|---|---|
| [14,2+9a,1+9v,8+9w] | [7,1+4a,10a+5v,4+10(1-v)-a+(4+a)w] | [0,0,0,a,1-v] | [0,0,a,1-v,e], e+2aw=a+w |
| That seven-leading row | [3,10+2a,9+5a+3v,1+15(1-v)+2w] | [0,0,1,1,1-v] | [0,1,1,1-v,f], f+a(1-w)=1 |
| That three-leading row, NG arm | [1,15+a,...] | first three [0,0,1] | first three [0,1,0] |

Every NG step preserves width exactly. The canonical clocks are k-1, (k-1)-1 和 ((k-1)-1)-1. Each step uses actual_predecessor, retains its complete pointwise nextColumns join, and derives a positive preceding clock from the accepted width bound. The profile lemmas retain both reflected terminal ports e/f. They do not choose an independently existing row.

A growing output cannot begin14: the outer emission together with the actual low quotient excludes it. A growing predecessor of the seven-leading row has outer source16, so its second emitted column is at least6, while the target second is at most5.

For the final three-leading row's growing alternative, the source begins [12,7+2a+9A,2+3a+3v+9B,...], with a<=A, low carries [0,1,A,B], reflected bits A,B,C. If v=0, its fourth emission is at most15, while the target is16 or18. If v=1, that emission is at least4, while the target is1 or3. Both contradictions retain the actual reflected bit C. The nongrowing alternative reaches SAME [1,15+a], contradicted by the accepted Actual196OuterOneGlobal.actual196_outer_one_tail bound second<=10.

## Wraps 和 boundaries

The ng_seven_third scalar retains x=9 at a=v=0; no growing-head convention substitutes for the actual profile. Every low/reflected boundary index is justified from actual source width at least4. Width4 coincidences remain in the exact carry equations rather than being assumed absent. The final actual theorem starts at width5, so all three nongrowing widths remain5 or larger.

The preliminary growing-head14 route was rejected before source publication: source13 with low carry1 emits4, not14. No invalid parity shortcut or approximate profile is used.

## Evidence 和 limits

Twelve helper declarations are copied literally from the accepted Task42 source, with full donor pins. Ten new scalar assertions were checked once on their finite bit/remainder domains:3360 assignments,60 eligible tuples,0 counterexamples. This diagnostic is not a Lean proof or an actual-orbit computation; its saved result is bound by author checks without replay. The theorem source uses explicit bit splits and arithmetic, not this diagnostic or a finite graph certificate.

No by_contra, native_decide, sorry, admit, custom axiom, original transcript, archive, opaque object, native process, ref mutation or workflow action is used. The separate Task15/17/40 gates of the older high-classifier composition are not upgraded by this standalone source. The low-oldest family and outer u=0 remain outside this obstruction. P196 remains unresolved.
