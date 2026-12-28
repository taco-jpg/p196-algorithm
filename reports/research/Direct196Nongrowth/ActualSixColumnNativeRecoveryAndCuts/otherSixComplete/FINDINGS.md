# Two remaining low-outer J arms: sixth-column predecessors

Source status: SOURCE_ONLY_UNCOMPILED. Author comparison: PASS1601/14, one comparison, zero failed comparisons or source/audit corrections.

## New computation

Only [1,3,10,13,10,d] 和 [1,3,10,13,11,d], with d=9..18, were extended. The exact existing Root constructor3cce1639a89b37a24e032fe9c6ff07b898f2bb34 was reused. The driver 和 complete input were saved before one batch invocation. Each of the two saved five-column bases was extended once.

The existing fourteen-row source c6df3c8cb51657c0d5454b6786274c08eae6070e 和 saved result f03af7099263ddb340df4d83815a15cc51cc6257 supplied16 growing parents per assigned base, in their original order. Their nongrowing lists were empty. No five-column inverse was recomputed.

| J prefix | Sixth coefficient | Predecessor count |
|---|---:|---:|
| [1,3,10,13,10] | 9,10,11,12,13 | 32 each |
| [1,3,10,13,10] | 14 | 24 |
| [1,3,10,13,10] | 15 | 8 |
| [1,3,10,13,10] | 16,17,18 | 0 |
| [1,3,10,13,11] | 9,10,11,12,13,14 | 32 each |
| [1,3,10,13,11] | 15 | 24 |
| [1,3,10,13,11] | 16 | 8 |
| [1,3,10,13,11] | 17,18 | 0 |

There are20 targets 和416 predecessor entries, all growing. Both original J arms retain completions. The following reflected carry of J remains free; no terminal-bit premise was added. No descendant extension was performed.

## Lean outputs

P196.Direct196Nongrowth.TwoLowJSixPredecessors contains the exact20-row table, checked_rows, row_exact, predecessor_supported, plus the conditional upper bounds15/16. The full public arities are0/3/4/4/4. Its kernel decide certificate has not run here.

P196.Direct196Nongrowth.TwoLowJSixEmptyRank contains a five-node rank-zero tree for exactly the empty targets. Its checked-row proof imports the new table's five empty equalities. The proof does not reevaluate an old inverse or repeat rank induction.

The full6 numeric196_not_empty_six takes t,51≤t,d,L,the SAME Canonical(orbit196t)dL, and the exact six-prefix membership in the empty target list. It applies the existing full12 Actual196VariableWidthRank.numeric196_time_le_rank at width6/rank0, yielding t−50≤0 and a contradiction. Two full8 consequences yield the respective tail bounds15/16 from the exact canonical six-prefix equality and tail≤18.

For the retained original J, the same clock is(T−6)−7. CommonFrame110 gives this time≥97, so51≤time needs no new original caller premise. Support388/Root own the later whole-original-domain attachment.

## Validation

The author comparison checks all416 listed new sixth edges, source/data ordering, five fresh rank nodes,15 local/imported theorem calls with64 operands,39 audit operands, ten public contracts, four finite/arithmetic certificates. The new edge checks validate listed sixth transitions only; they do not rerun the inverse producer.

Existing2076 table authority 和 exact277 variable-rank authority are reused. Current Long196 object compatibility, both new source pairs' independent review, and native compilation remain pending. P196 remains undecided.

All construction inputs, code, first source pairs, complete data, author input/checker/result, and preparation history are preserved. The author input is fully saved as13 exact parts; its whole digest is computed-only. The whole report exists and also has bounded readback parts.
