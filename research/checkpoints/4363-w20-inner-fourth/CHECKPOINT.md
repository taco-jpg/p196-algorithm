# W20/T240 fourth-column finite checkpoint

Source base: e89197caefb9cf582d85de68a9eca6712e29a28f. Coordination: issue 481, comment 8026096299.

## Status

The finite graph and all 905,388 independent local normalization witness controls completed successfully. FourthFinite.lean is an UNVERIFIED Lean draft; root owns the only combined compiler/replay gate. No cap solver, query restart, or constraint activation occurred here.

The frozen relation is orbit's 3be2c37eadcd69588bb2e05b433e1a5a8b748ac4, FourthRelation.lean SHA256 e6ce6c5857f1fcb6b11c0224853815fe18eea8f00d9c96f01f1907e802c9c6c1. Exact inputs are preserved under inputs/. The generator expects those three files beside audit_fourth.mjs; copy them from inputs/ when reproducing. FourthFinite.lean SHA256 3a5912458eb3655f953c4e49bc91f07a1fdf908b5fefa1017ab23b0d4ffccac9.

## Computed result

Triple code is 361*x+19*z+y. The initial domain is thirdDomain 4 crossed with y in 0..18. Synchronous predecessor/successor pruning yields totals [2698,1605,884,641,578,573,566,562,561], then stabilizes. Final phase counts are [86,31,37,57,65,27,35,48,59,24,29,63]. There are 4,357 initial edges and 970 final edges.

Projection onto the established pair code 19*x+z removes exactly 12 pair choices, reducing the phase-total count from 142 to 130. Exact arrays and decoded removals are in fourth-projected-pairs.json. These are necessary relaxation restrictions, not a claim that any cap exists. The penultimate scalar domains remain unchanged; every phase still permits y=9.

The previously surviving nonscalar relaxed pair cycle has a fourth-coordinate lift y=[9,12,4,10,1,1,2,3,6,10,1,4]. This explicitly demonstrates a remaining relaxation obstruction. It is not a physical cap and imposes no equality between actual rows twelve steps apart.

## Actual saved work

compute_fourth_original.js is the original executed graph computation. compute_fourth.mjs changes only an optional audit hook; audit_fourth.mjs compares every generated witness against independent forward/reverse sequential normalization, retaining one shared predecessor and inlet in stationary phases. The actual successful process summary is in fourth-local-control-run.json. Full original/final edges, all pruning stages, witnesses, and projection arrays are in fourth-graph.json.

The Lean draft supplies the requested fourthCode/fourthPairB/fourthDomain/fourthPrune APIs, exact initial certificate, eight pruning rounds, 561-state count, literal pair projection/removed tables and their 130/12 counts. Every proof uses decide +kernel; no sorry, admit, or added axiom appears. These proof scripts are not yet established results until the root-owned gate passes.

## Continuation

Root's actual240 consumer draft is a0923b1fc4c7a63fc0289a369891bbda29e53b6b, research/checkpoints/4363-t240-fourth/FourthGraph.lean.txt. It preserves the true 239-to-0 edge and requires width at least four. Root's foundational relation/physical gate is 51544623935. Integrate this finite draft only through that owned proof branch. If kernel evaluation is costly, split by stage/phase without changing certificate statements or tables. No live constructor input is changed.
