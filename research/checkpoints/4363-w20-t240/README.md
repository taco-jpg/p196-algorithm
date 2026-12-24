# W20/scalar T240 construction checkpoint

Status: **UNDECIDED**. Width23 returned UNKNOWN after900.240186268s. No accepted junction,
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
- checkpoint.json: retired actual width11 cursor,74973 branches,
  42501 contradictions, depth562. No future search should restart it.
- solve.py: imports the original moving_scalar_seam.py constructor 和
  independent integer validators, retaining all physical equations.
- T240Spec.lean: executable normalization checker, construction target,
  和 exact fold-depth geometry. The first specification version passed
  Lean4.19 compilation 和 official kernel replay in run51515682436.
  Both geometry endpoints passed compilation 和 official replay in corrected run51516930931.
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

## Current outcome 和 new checked mathematics

The unchanged W23/T240/mask1000 formula returned UNKNOWN (timeout), not UNSAT,
in run51516930931. Exact SMT2 SHA256:
e710fd36dc159a7bfef6a29cc898fa206b2c01c0d8c0ba2c4452d5f74a3029fd.
Full CI inputs 和 logs are committed at receipts/width23-run51516930931.zip,
SHA2567814a9720b90d167c2f961cfa0e1a1a83aefe5256843652f89ca74dace232425.
The retired run archive 和 actual final74973-node cursor are also preserved.
The identical solver query is not restarted by this archival commit.

Tail.lean now proves directly from the unchanged complete capsB predicate:
- caps_scalar_tail: last(J_t)=scalar(t) for every t<240.
- caps_odd_tail_carry: at every odd t<240, the actual low carry immediately
  before that coefficient equals scalarCarry(t).
- edge_tail_data binds both statements to actual source normalization,
  including width1 和 the moving/nonmoving terminal output equations.

Lean4.19 compilation 和 official lean4checker replay both returned0.
Replay took164.890294776s. Independent exact-source semantic review passed.
Only propext/Classical.choice/Quot.sound occur in endpoint axiom inventories.
Source SHA256756eb1c400aff8474caf747589bfe04a1db02c2eff790145932692afebf59499.
See tail-verification.json 和 tail-build.log for exact object/log/tool hashes.
This is targeted research-module verification, not a whole-repository gate.

The proof uses the nonmoving even residue2mod4 guard, then works backwards
through residues1,0,3. The actual239-to0 edge is retained. It is not a width
reduction: even phases can retain an opposite low carry despite a scalar
last coefficient. Removing the last column is therefore unjustified.
The local inverse arithmetic 和 scalar erasure context are prior foundations;
no generic normalization or inversion theorem is claimed as new.

Outstanding object: an accepted complete cap cycle 和 raw q240→q243 return.
The new necessary tail laws may reduce its constructive representation.
No cut has yet entered a solver. No existence or exclusion is claimed.

Reproduce this standalone checkpoint with the pinned toolchain using
`lake build T240Spec Tail`, then `lake env $LEAN4CHECKER T240Spec Tail`.
The official checker must be the matching v4.19.0 release.
Claim: https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-8022031721
Residue-scope reply: https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-8021957062
