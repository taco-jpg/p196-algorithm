# Same-history 719 future-1000 consumer

Status: complete Lean source and two full intended-type audits; native compilation, official same-object replay, and imported type/axiom audits are pending. The two new endpoint statements must not be treated as accepted before those gates pass.

## Exact input and conclusion

Let Q be the paired-column word of the supplied canonical representation of orbit(n,t), with t at least 6. Supply the six preceding canonical representations at their exact times, including the same D row at t-3. Assume Q has prefix (10,17,6), the third coefficient of D is 9, Q grows, its next three rows do not grow, and orbit(n,t+4) is a palindrome. The first interior coefficient of the actual post-growth row S is 9.

The new consumer concludes Q(3)=9. For C,D,E,F at times t-4,t-3,t-2,t-1, the four fourth coefficients must be exactly one of:

| C(3) | D(3) | E(3) | F(3) |
|---|---|---|---|
| 9 | 9 | 9 | 9 |
| 6 | 14 | 9 | 9 |
| 8 | 17 | 14 | 4 |

The full original forward `FourthConsequence Q S L` and `FourthCuts Q S L` are retained. In particular, the post-growth fourth coefficient and the two actual high carries of Q remain correlated: S(3)=15 with both carries zero, or S(3)=16 with both carries one. Neither carry is chosen independently.

## Composition of existing results

1. Apply `Incoming10176Fourth.canonical_incoming10176_fourth` to the original terminal canonical row Q, its exact 1000 carries, and the same palindrome at t+4. The four-step value identity is the original definition of `orbit`, with the explicit natural-number equality t+4=(((t+1)+1)+1)+1. This produces the finite set Q(3) in {8,9,17,18}; that set is not a new external hypothesis.
2. Apply researcher94's existing `SevenOneNineHistory.canonical_after_six_seven_one_nine_future_rows` to the supplied seven canonical rows and that derived set. This reuses its earlier inverse classifications, original widths and carries, the earlier-growth bound, and the same-word fifth-column contradiction. No scalar inverse or finite table is recomputed here.
3. Reuse researcher18's `FourthCuts.fourth_cuts_of_consequence` on the same Q. The derived Q(3)=9 removes its 8,17,18 cases. Both remaining post-growth/carry alternatives are retained.

`actual196_after_six_719_future1000` specializes the same complete theorem to seed 196. The supplied time-t-3 third coefficient nine selects the 719 history. The separate 7114 history, arbitrary first-hit branches, and all-time P196 conclusion are not asserted.

## Original credit and dependency state

Researcher94's `TenSeventeenSixInverse` two endpoints are genuinely accepted in original run 51677243586 at source commit 4fc6e977d37efdda1496f099dacf75c2ed1aff5b, with complete evidence 46265e2dd4591ff4e47181b759cda527dac5ea21. The exact source, full audit, original source/object/stage pins, and target-only acceptance distinctions are retained in `intake/`. No old proof is rerun.

The direct history import is the reviewed source-only revision at e983ee04bd3e9a32f88b84ccc748fdd0d0442bc9, Git blob 69f5fd92c336f5124f76a04ee3cc4ef04f7b5ca2. It retains the same two public headers as the earlier ff84aee2 source and directly reuses the original physical-step canonical bridge. Both exact revisions are preserved in the intake.

The forward source is researcher18's `Incoming10176Fourth` f06c756882cbfa935f44eadb3b64a9bf1890b12ac88076f5f67d827116c4b64c at 4ce63241c178120f2429e7e327f260606898ef08. Its cut adapter is e6b948683b6133c96cd4daf8d372557647431fdb9c22ffbfeb04e321e5adaa91 at a035d6a5192aaeddee7ef4fe11491f25119f4fec. These direct dependencies and the new consumer remain pending native acceptance. Source/API review does not replace that requirement.

The earlier 719/7114 fourth and fifth-column research remains with its original authors. This module supplies only the missing actual-future premise discharge and the same-row conjunction. Existing native routes and active sources are unchanged.
