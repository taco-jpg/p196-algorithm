# Complete paired end blocks in the existing W20 joint support

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source 8c5dc0244a1106a1f4a543fb109d75f07477cebf. P196 remains unresolved.
The first hosted build failed only on Bool.and_eq_true.mpr. Two rewrites replace
those applications; all theorem statements remain unchanged. The original
70a232e3 source review remains a semantic review, not a successful compiler run.
The parent owns the canonical gate and publication.

Current correspondence: [canonical source](../lean/P196/W20ScalarT240/PairedEndSupport.lean), [registry](../lean/registry.d/W20PairedEndSupport.json), [source manifest](research/W20PairedEndSupport/source_manifest.json), [merged receipt](research/W20PairedEndSupport/verification.json), and [earlier fresh receipt](research/W20PairedEndSupport/verification-fresh-c9b315c5.json). The [checkpoint map](../research/checkpoints/494839-w20-paired-ends/README.md) preserves the original pending status, source-only review, frozen copy, and cost arithmetic separately from the completed gate.

The [failed run51548094030](https://github.com/taco-jpg/p196-algorithm/actions/runs/51548094030) and [retained log](research/W20PairedEndSupport/failed-59aa99a4.log) belong to the [exact original source](https://github.com/taco-jpg/p196-algorithm/blob/59aa99a481f25d46c98d76bc1b83cba6b9324aa2/lean/P196/W20ScalarT240/PairedEndSupport.lean). That source matches the source-review hash. Comparison with the current module confirms exactly the two recorded Boolean rewrites; all other source bytes are identical. The ownership and pending-application paragraphs below retain their original checkpoint scope.

## Exact new source

Module: P196.W20ScalarT240.PairedEndSupport.
Namespace: W20ScalarT240.JointChargeSupport.
Source SHA-256: b599eba6cb54e4d697288fb4a542cc6c1caea122818f70b0b2886222a66c113f.

The source imports only the established JointChargeSupport module. It neither
imports the pending outer-profile and inner-fourth certificates nor regenerates
their finite tables.

## Mathematical statement

For an accepted original clock-zero edge, retain the supplied arbitrary masks
for all eight physical fields and the actual source charge. Choose the actual
source prefix of length a and actual source suffix of length b from their two
candidate tables. One such COMPLETE pair works for every column and every
physical field under the old joint support algorithm.

pinEnds intersects the old field masks with coefficient equalities at the two
ends. Only field zero receives new equalities, and it is the SAME source
coefficient already used by both the physical cell and residue transition.
Overlap between the two blocks is allowed; both conditions are intersected.

Public endpoints:
- edge_pinned_values_survive: fixed actual prefix/suffix, all actual fields.
- edge_paired_branch_survives: one pair from the two tables, shared by all fields.
- edge_paired_branch_survives_actual_ports: singleton original boundary states.
- edge_paired_value_survives: optional union after full support for each pair.

Every endpoint retains the original edgeB, clock-zero hypothesis, source-charge
equation, and arbitrary field-domain-fit premise. Boundary masks must contain
the actual low/high codes. The singleton wrapper pins both codes exactly.

## Specific W23 instantiation

For each actual odd t in {45,47,49,51,53}+{0,80,160}, take:
- a = profileWidth(t % 80), outer table = profileDomain(t % 80);
- b = 4, suffixes = fourthDomain 8 (t % 12), decoded as
  [code % 19, code / 19 % 19, code / 361, scalar t];
- residue = oddWidthCharges.getD t 0;
- start physical code = leftLow t (cut t) + 2 * leftHigh t (cut t);
- end physical code = scalarCarry t + 2 * scalarCarry t.

The suffix's last coefficient is justified by established caps_scalar_tail.
The two candidate-table memberships will be supplied by the separately gated
outer profile and FourthGraph consumer. There is no shorter row-period premise.
Offsets 0,80,160 change the inner phase by 0,8,4 modulo12 respectively.

The other twelve (even) profile rows keep their existing ordinary table
propagation. No new 440-state relation is introduced.

## Cost estimate from existing literal table sizes

The final inner phase counts are:
[86,31,37,57,65,27,35,48,59,24,29,63].

Raw paired branches for the fifteen odd rows:
[
  {
    "t": 45,
    "outerCount": 106,
    "innerPhase": 9,
    "innerCount": 24,
    "pairs": 2544
  },
  {
    "t": 47,
    "outerCount": 51,
    "innerPhase": 11,
    "innerCount": 63,
    "pairs": 3213
  },
  {
    "t": 49,
    "outerCount": 33,
    "innerPhase": 1,
    "innerCount": 31,
    "pairs": 1023
  },
  {
    "t": 51,
    "outerCount": 20,
    "innerPhase": 3,
    "innerCount": 57,
    "pairs": 1140
  },
  {
    "t": 53,
    "outerCount": 19,
    "innerPhase": 5,
    "innerCount": 27,
    "pairs": 513
  },
  {
    "t": 125,
    "outerCount": 106,
    "innerPhase": 5,
    "innerCount": 27,
    "pairs": 2862
  },
  {
    "t": 127,
    "outerCount": 51,
    "innerPhase": 7,
    "innerCount": 48,
    "pairs": 2448
  },
  {
    "t": 129,
    "outerCount": 33,
    "innerPhase": 9,
    "innerCount": 24,
    "pairs": 792
  },
  {
    "t": 131,
    "outerCount": 20,
    "innerPhase": 11,
    "innerCount": 63,
    "pairs": 1260
  },
  {
    "t": 133,
    "outerCount": 19,
    "innerPhase": 1,
    "innerCount": 31,
    "pairs": 589
  },
  {
    "t": 205,
    "outerCount": 106,
    "innerPhase": 1,
    "innerCount": 31,
    "pairs": 3286
  },
  {
    "t": 207,
    "outerCount": 51,
    "innerPhase": 3,
    "innerCount": 57,
    "pairs": 2907
  },
  {
    "t": 209,
    "outerCount": 33,
    "innerPhase": 5,
    "innerCount": 27,
    "pairs": 891
  },
  {
    "t": 211,
    "outerCount": 20,
    "innerPhase": 7,
    "innerCount": 48,
    "pairs": 960
  },
  {
    "t": 213,
    "outerCount": 19,
    "innerPhase": 9,
    "innerCount": 24,
    "pairs": 456
  }
]

There are 24884 raw pairs per snapshot, with maximum3286 at actual phase205.
These counts are list-length arithmetic on existing literal tables, not a new
census, graph computation, support run, or measured pruning result.

A naive scan over23 columns and76 physical tuples times11 residues for each
pair visits478469552 candidate entries per snapshot. Tuple rejection against
the supplied old masks and reuse of unchanged middle layers can reduce this
cost. Any optimized application must retain the exact specified full-branch
support relation; no such optimization is claimed verified here.

## Prior work and ownership

- Verified physical fourth adapter: main7ecde82274b2655effdda373f6751d84b83120c6.
  Issue481/8026096299 records four endpoint replays.
- Inner fourth finite/actual240 source52673a84f0e76efdc7622b7f2e3a47163972aaf8
  remains pending at this read. Finite graph and exact240-length diagnostic
  belong to4363; no graph/census is repeated.
- Outer27-table profile source is parent/semantic-owned; no table was changed.
- Existing optional modulo11 circuits are4363 route-owned and inactive. This
  source emits no CNF, clause, or producer modification.
- Frontier owns a separate disposable current06d4 application control.
- Semantic owns the independent source review and profile assignment binder.
- Parent owns hosted compilation, kernel replay, checkpoint publication,
  current-query coordination, and any accepted producer integration.

## Exact retrieved sources

JointChargeSupport, main7ecde822: Git blob7bafb506e47ca0f77d4d607e1698c1f8d020d607.
JointPhysical, same main: blob436c24b761df9842ae6ac4484adfcc4eb3599bd6.
OriginalRow, same main: blob043d0976c3d888aa4919da64c8444567d6dc2c0e.
Paths, same main: blob92f5e8e89ea28083acd4c5579e6594597504f454.
PhaseCharge, same main: blob508a2fa99abe62f935f5fe1ed0b636cd798d7be5.
FourthGraph, source52673: blob91dbc92520af619796c587c594d395cb339c4272.
FourthFinite, source52673: blobdbabb49ec649f05a498925507b740bdf7979e03e.
Original row-support.js,06d4cba1: blob8aa2b80b467c3747b9b42898fc2844123a5713a9.

Current issue read:481/8026096299,8026520556,8026342547,8026093721,
8025607276,8026128399,8025506522,8024797059,8024540997.
Parent's narrow coupling reservation:481/8026826312.

No cap witness, SAT/UNSAT result, global cap exclusion, or P196 verdict is
asserted by this work.
