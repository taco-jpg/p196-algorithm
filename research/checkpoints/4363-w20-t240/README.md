# W20/scalar T240 construction checkpoint

Status: **UNDECIDED**. Active target is width23. No accepted junction,
decimal Lychrel instance, or P196 verdict. Research source stays outside
the verified main Lean tree.

## Exact target 和 all-time endpoint

Base10, actual overflow clock [1,0],240 physical rows, moving-cut mask
[1,0,0,0]. The scalar rows are [8,16,14,10,2,4]. Each edge retains actual
low/high carry exits, both boundary output equations, source bounds, 和
literal239→0. A complete candidate moves each cut60 coefficients (three
W20 tiles), with zero scalar-length gain. Initial scalar length2 follows
2,1,1,2 by phase mod4 和 stays positive.

The exact existing endpoint is P8UniversalPump.t240_return_suffices in
lean/P196/P8UniversalPump/Main.lean. With C=J0++[8,8]++J0.reverse, it needs
the complete raw equality wordIter240(template0 240 C)=template0 243 C.
No new shield or soundness framework is needed. Independent route audit
matched all8 fixture root rows 和 W20 rows to rootHeads/outerBands used
by the existing template definition.

## Dedup correction

The first intake used the narrower MultiCounterJunction moving-seam table
through width10. Orbit/research audit subsequently identified stronger
P8CentreDepthBound coverage: rec0 depth at most23, all phases/all periods
(COMPUTED/PAPER, not a Lean theorem). Here the guaranteed lattice prefix
ends at |B|+q_t 和 the half-width equals |B|+q_t+W+1, because scalar stock
is1 or2. Thus depth is at mostW+1 in EVERY phase, not only at return.

Consequently width11 和 width16 were duplicate search cells. They are
retired; their results carry no novelty or new-exclusion claim. The prior
width11 DFS cursor remains preserved with RETIRED_OVERLAP status, 和 its
entry point refuses to resume it. The first unexcluded width in this
fixed-stock class is23 (depth24). The corrected workflow cancels the old
job in its isolated concurrency group 和 runs only that new predicate.

The two Lean geometry lemmas fixed_stock_half_length 和
fixed_stock_front_depth record this exact depth implication. They do
not assume the old computed exclusion as an axiom or formalize it.

## Retained actual work

- csp.js: exact finite-domain equations, generalized arc consistency,
  deterministic depth-first procedure 和 cursor restoration.
- checkpoint.json: retired actual width11 cursor,24973 branches,
  13986 contradictions, depth518. No future search should restart it.
- solve.py: imports the original moving_scalar_seam.py constructor 和
  independent integer validators, retaining all physical equations.
- T240Spec.lean: executable normalization checker, construction target,
  和 exact fold-depth geometry. The first specification version passed
  Lean4.19 compilation 和 official kernel replay in run51515682436.
  New geometry endpoints require matching later receipts.
- validate.js/validation.json:4800 lowcarry,4800 highcarry,4800 highdigit
  comparisons 和1028 independent ordinary-integer edge checks among
  7200 sampled phase/source cases. These are functional controls,
  not an all-time result or a solver-to-Lean equivalence theorem.

A formal equivalence proof between solver encoding 和 Lean checker is
absent. A SAT candidate must pass actual Lean checking 和 the complete
raw-return endpoint. UNSAT alone is not a Lean theorem.

## Provenance 和 recovery

Baseline f0226331937874c910faa84d6bf48c4f426e94a3.
Original claim: https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-8021378135
Checkpoint: https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-8021589274
Dedup correction: https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-8021784085

The original charge ledger, physical-window equations, previous depth
census 和 all-time theorem are credited unchanged. The width23 workflow
preserves its exact SMT2 input, solver receipt 和 Lean logs as artifacts.
A900s timeout stays UNKNOWN. No repeated width11/16 solve is authorized
by this checkpoint.
