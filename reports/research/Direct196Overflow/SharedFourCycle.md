# Shared four-column inverse cycle

## Status and scope

New Lean draft, pending the parent-owned canonical compile and axiom audit.
This is an obstruction to a particular finite-prefix rank certificate.
It is not an actual reverse-add cycle, an infinite decimal orbit, or a proof
or disproof of the196 conjecture.

- Lean path: `lean/P196/Direct196Overflow/SharedFourCycle.lean`.
- Lean blob: `1dd46ed06a4ba5ef2afae33d13b6e610eef6af30`.
- Namespace: `Direct196Overflow.SharedFourCycle`.
- Endpoints: `entries_checked`, `cycle_checked`, `no_checked_long_tree`.
- Reused checker: `P196.Agent117RemainingCycles.PrefixCycle`,
  unchanged source blob `782729cb3996e42c3927e6b20a6e0e85f7fbf44b`.
- Reused width guard: `P196.Agent104P620Witness.LongRowsBase`.
- Existing saved computation: checkpoint `03cf9b3`,
  `two_overflow_inverse_branches.json.gz`.
- Fixed-walk data blob: `03a6721f3a8a05992aacab8634117daede759069`.
- Extraction script blob: `7a86024d251f9ca463840be65cb4dc8e88b8f206`.

## Exact finite witnesses

The saved backward entry paths from [11,0,11,0] and [11,0,11,11]
both reach [1,7,5,15] after63 edges. They share the path after their eighth edge.

The third root [11,11,0,0] has this exact eleven-edge connector:

```
[11,11,0,0]
[5,15,9,9]
[2,17,14,4]
[1,8,17,1]
[10,7,9,11]
[9,17,1,9]
[4,18,10,4]
[2,9,5,2]
[1,4,12,10]
[10,3,9,1]
[5,1,9,10]
[2,10,14,4]
```

Its final row is already at index41 of both saved entry paths. Reusing the
remaining22 edges gives a33-edge entry to the same cycle. No closure search
was restarted for the third target.

The common closed backward walk is:

```
[1,7,5,15]
[10,15,9,5]
[5,7,9,12]
[14,2,7,5]
[7,1,3,12]
[3,10,11,5]
[12,7,4,10]
[6,3,12,4]
[3,1,16,1]
[1,10,17,10]
[10,18,8,2]
[5,9,4,1]
[2,14,11,10]
[1,7,5,15]
```

Every edge carries an explicit inlet0 or1. The existing `walkOK` checks
the exact `forwardPrefix`, coefficient bounds, and positive outer coefficient.
Its accepted semantic theorem proves membership in the complete inverse.

## Why this respects the width-four rank method

The endpoint assumes exactly
`CheckedRows tree (longPred 4)`, not closure under the unrestricted inverse
at arbitrary widths. The private conversion uses the existing theorem
`LongCompatible.length_eq` to show every edge remains a `LongEdge 4`.
The initial target width is checked in `entries_checked`.

The existing path-composition and cycle-power theorems produce backward walks
of arbitrary length. The existing `backPath_rank`, supplied with the accepted
`longPred_complete`, would bound every such length by the rank of the initial
root. This contradiction shows that none of the three roots can have a lookup
in any rank tree satisfying the stated complete width-four row check.

No exact short-boundary hypothesis is needed for this method obstruction:
the entire certified cycle already remains at width four.

## Reproduction

Place the checkpoint artifacts beside the existing
`two_overflow_inverse_branches.json.gz`, then run:

```sh
python research/checkpoints/direct196-overflow-e764/extract_shared_four_cycle.py
```

Or supply `--source-data PATH --output PATH`.
The extractor reads saved paths only and checks95 stored segment edges with
the two possible forward-prefix inlet bits. It does not enumerate a new
predecessor closure. Python output remains computational evidence; Lean checks
the finite forward walks independently.

## Significance and open boundary

The new rank7 exclusion for [11,11,0,11] removes one fourth-column refinement
of an actual196 overflowing-palindrome predecessor. The other three binary
four-column roots all admit this shared abstract cycle. Therefore continuing
the identical complete four-column rank method cannot eliminate them.
Additional source correlation or more information is required.
This certificate makes no claim that the three abstract entry paths can occur
in the actual196 orbit, or that the chosen inlet sequence is globally coherent.
