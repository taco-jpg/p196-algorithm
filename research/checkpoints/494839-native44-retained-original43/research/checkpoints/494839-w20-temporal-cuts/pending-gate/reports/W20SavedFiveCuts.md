# Seven actual outer-prefix exclusions 和 coefficient consequences

Status: PENDING CANONICAL VERIFICATION. The six-module group has1383 finite valuations, expressed as ordinary Lean kernel decisions. Complete source drafts 和 independent source reviews are available; compilation, official replay 和 endpoint audits remain pending.

# Saved five-cell projection intake: two targeted cuts

Status: complete source-only Lean draft. No Lean compilation, official replay,
axiom audit, fresh prefix enumeration, solver, or producer mutation was run.

## Exact source and scope

`P196/W20ScalarT240/SavedFiveCuts.lean` imports the pending complete-profile
application and WidthFive package. It uses the already accepted original
finite tables in PrefixWindow45.lean, not the saved five-cell graph and not
the later forward-domain tables.

The two main actual-cap endpoints have an explicit `5 <= width` hypothesis.
Their optional `_of_caps` wrappers derive that hypothesis with WidthFive.
For each independent offset b in {0,80,160}, they assert:

- `(rows.getD (b+49) []).take 3 != [10,3,10]`;
- `(rows.getD (b+50) []).take 3 != [0,8,1]`.

The original `capsB width rows = true` premise remains. No actual cap witness,
head9 exclusion, shorter trajectory period, or P196 decision is asserted.

## Mathematical argument

All coefficient indices below are zero based. At phase48, the original
ports are low0, high0, preceding digit0, clock1, advance1, consumed7.
Among the existing 77 four-cell domain rows and their two possible inward
carries, output triple [10,3,10] requires source prefix [7,3,0,9] or
[7,12,0,9]. Let x be the actual fifth source coefficient, and c the carry
from the actual omitted suffix after it. Producing the third target value10
requires floor((x+c)/10)=1. The fourth target coefficient is then x mod10,
because the corresponding high digit is (9+1) mod10=0. Consequently it is
at most9. The original five-cell partial checker computes this carry link;
it is not replaced by an independently selected fourth-cell carry.

Suppose phase49 now starts [10,3,10,a], with a<=9. Its clock0 ports are low0
and high1. Writing e for its actual carry after coefficient3, the phase50
third value is floor((a+e)/10), hence0 or1. The old phase50 domain contains
no [0,8,0], so a=9 and e=1. The complete phase50 four-prefix is [0,8,1,0].

The next true edge has phase50 ports low1, high0, preceding5, clock1,
advance0. It gives phase51 prefix [6,8,9,1], independently of the deeper
binary inlet. At phase51, ports low1, high0, clock0, advance0 give a
phase52 second coefficient16. Every old phase52 domain row has second
coefficient8 or17. This is the contradiction.

Finally, among the original 33 phase49 triples, an actual three-cell edge
to [0,8,1] has the unique predecessor [10,3,10]. Thus the phase50 cut
follows from the phase49 cut using the same actual predecessor row.

## Finite proof obligations

The draft uses standard `decide +kernel`, never `native_decide`:

| Obligation | Valuations |
| --- | ---: |
| Existing phase48 domain, two inward carries | 77*2 = 154 |
| Two classified prefixes, actual fifth cell0..18, two deeper carries | 2*19*2 = 76 |
| Fourth cell0..9 and three shared actual prefix edges | 10*2^3 = 80 |
| Existing phase49 domain, two inward carries | 33*2 = 66 |
| Total | 376 |

These Lean reductions have been written but not executed. The saved
five-cell census is not rerun or used as an axiom. All finite transitions
are recomputed from the original `partialEdgeB` in the proposed proof.

## Actual-prefix binding

The cap proof uses `caps_window_partial_edge` at k=4 and k=5 for phase48,
then k=4 for phases49,50,51. It keeps the same original intermediate rows.
The carry at actual time b+s and prefix length k is exactly:

`(norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2`.

At width5 the phase48 five-cell suffix is empty, so this specializes to
the actual scalar inlet. It is not unconstrained. Only the existing
exterior-port transport is reused across the three offsets; no rows or
scalar inlets are identified across laps.

## Provenance and unfinished scope

The motivating files were retrieved at exact commit
`994dc301e1c169a916224a01116efea0992e0e09` from
`research/checkpoints/494839-w20-window45_and_assembly/window45/`.
The two saved viable graphs retain 483 and445 initial five-prefixes for
heads4 and9 respectively. They were only decompressed and inspected.

The four phase52 cuts 和 the phase53 [12,18] cut are outside the original
two-cut module. Their complete companion sources are described below. The
five modules remain subject to the same pending canonical verification gate.

The only repeated source fragments are tiny Boolean-checker extraction
and the existing private Std take-succ convenience helper. The existing
normalization and actual-cap projection proofs are imported unchanged.

## Completed additional source packages

SavedFiveThreeCuts7a037d1a excludes[13,8,13],[13,17,1],[13,17,5] at actual phase52 with actual fourth bounds12/10/11 and546 pending kernel valuations. The actual suffix identity c4=(Q48[4]+c5)/10 is proved from norm_append_eq.

SavedFiveSpecial52e0a669ca excludes[13,8,9] using only width4 and actual49..52 four-prefixes. The same phase50 fourth coefficient would be both<=17 and18. Its252 finite obligations are explicit.

SavedFivePhase536a1eff37 excludes[12,18] at actual phase53 by the76-case inverse fromoriginaldomain52 and the Special52 theorem.

SavedFiveValuesb5501529 composes all required tuple exclusions with107 literal Forward-table projection checks. For each b=0,80,160 it excludes Q[b+49][2]=10,Q[b+50][2]=1,Q[b+52][2]=1/5,Q[b+53][1]=18. There are15 excluded value pairs on12 distinct coefficient IDs. Its width23 Boolean consumer needs only the original AssignmentAgrees premise, retains23*t+j and checks all240 actual row IDs. It supplies no CNF-unit-clause or serializer assertion.

All new source-only semantic/API reviews passed. The complete group has5 modules/26 endpoints; together with temporalrelations there are7 modules/31 endpoints. Full compilation, official kernel replay and endpoint audits remain pending. All original sources andfailed preliminary 9-wrap reasoning are preserved in the source READMEs. This is not a full5-cell graph formalization or a P196 verdict.

## Actual low-carry consumer

SavedFiveCarry190f8ccf adds actual lowCarry(b+49,Q,3)=0, b0/80/160, independently of copied masks. The13 Forward49 rows 和 the excluded[10,3,10] give successive low exits1,0,0 for either binary inlet. Its26 existing-row/inlet checks add no graph enumeration. LowAssignmentAgrees 和 original C IDs are explicit. Source review09918280 passed; compilation remains pending. The six-module group has29 endpoints.
