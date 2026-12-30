# Phase53 two-to-fifteen correlated refinement

Status: SOURCE_ONLY_NEVER_INVOKED. Root retains sole native ownership.

## Exact sources

| Module | Git blob | Bytes | Planned audits |
|---|---|---:|---:|
| P196.W20ScalarT240.Terminal53TwoFifteenRefinedAlgebra | ef5639d6d57701f690d2c75ba1f821ff78d8b139 | 6178 | 3 |
| P196.W20ScalarT240.Terminal53TwoFifteenRefinedActual | c4756768c22f2f50b6179722dcdc4da21c804202 | 8773 | 3 |

Both source blobs are remote/full-readback exact.

## Original caller

`capsB width rows=true`, `base=0 ∨ base=80 ∨ base=160`, 和
`(rows.getD (base+53) []).take 3=[12,10,2]`.
Width4 follows internally from accepted WidthFive.

The producer retains the complete TwoFourth profile, its late exclusions,
the complete RemainingReturn i0 profile, 和 the complete incoming55/moving56
Fifteen profile. All rows share the same base 和 caps witness.

## Correlated endpoint

Let x be actual53fourth, a/b/c/d be the distinct actual53/54/55/56cut4,
w be actual56fourth, 和 z be actual57third.

| x | a | b | c | d | w | z |
|---:|---:|---|---:|---|---:|---:|
| 9 | 1 | 0 | 0 | free | 10 | 7 |
| 11 | 1 | free | 1 | 0 | 9 | 5 |
| 12 | 0 | free | 1 | free | 1 | 7 |
| 14 | 0 | free | 1 | 0 | 9 | 5 |
| 14 | 1 | 0 | 0 | free | 10 | 7 |
| 16 | 0 | free | 1 | 0 | 9 | 5 |
| 16 | 1 | free | 1 | free | 1 | 7 |
| 18 | 1 | free | 1 | 0 | 9 | 5 |

The source fourth therefore belongs to `[9,11,12,14,16,18]`.
Free coordinates remain present as actual witnesses; the alternative imposes no
extra condition on them.

## Exact binding

Accepted RemainingReturn i0 supplies actual53cut3one 和 actual56[14,12,15].
The copied actual_cut3 recurrence turns the SAME actual53 cut3 into
`(x+a)/10=1`; no cut3/cut4 identification is assumed.
Actual55 getter/cut equalities bind IncomingSelection. Actual56 getter/cut 和
actual57 third bind MovingSelection. The unchanged row54..57 definitions
retain the moving56 depth4-to-depth3 crop.

## Scope 和 verification

The new pure certificate has 19 bounded source blocks, each with 16 independent
bit assignments. These 304 new implications are planned Lean obligations;
the author performed no finite evaluation or native invocation.

The packet records 260 exact byte/declaration/caller binding checks,
33 own declarations, one instance,
34 retained called declarations,
12 full provider sources, 和 four exact copied helpers.
These checks are source custody evidence, not Lean acceptance.

Root owns the separate generic54 obstruction for the two w=10 arms.
This packet retains those arms without assuming the pending obstruction.
Semantic owns the separate global57 residual composition.
The original13 work remains preserved.

## Packet pins

COMPLETE_API.json: 4e0f87106f02bddfb048b87d87493ada61574e0c
SCOPE.json: 34a733de11b42af7dd37607e031d92715d97b9ad

No accepted provider replay, numerical query, compiler call, or ref write occurred.
