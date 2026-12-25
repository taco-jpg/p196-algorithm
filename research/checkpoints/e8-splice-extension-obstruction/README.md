# Exact splice-cycle extension obstruction

Status: SOURCE_ONLY_UNCOMPILED. The proposed source is independent of the failed Tree4 target 和 imports only original accepted615 dependencies.

## Result being proposed

The exact accepted two-column `spliceWalk` admits no all-time third-column extension with the same coupled parent carries. Consequently it admits no fourth-column `PeriodicPrefixWalk 4 k` extension for any positive `k`, preserving the entire original `304*k` period.

This conclusion concerns that SAME parent cycle. A depth-four periodic walk through retained witness478 could project to a different two-column cycle. Its existence remains open.

## Symbolic proof

Only original parent rows59,60,61 are needed:

| Phase | First two coefficients | Parent inlet |
|---|---|---|
|59|[4,10]|0|
|60|[9,0]|0|
|61|[10,0]|0|

Write the third coefficient/inlet at59 as `z,d`, at60 as `Z,e`, 和 the next third coefficient as `W`. The same parent carries give:

```
(z+d)/10 = 0
(Z+e)/10 = 0
```

The phase59 prefix equation, at coefficient index10, gives:

```
Z = (z+1)%10 + (z+d)%10
```

The actual phase60 crop has targetLeft=[4]. Its observed coefficient index10 is the next parent's second coefficient0; W is outside the observed eleven coefficients. Thus:

```
0 = Z%10 + (0+(Z+e)/10)%10
```

The second carry equation makes Z<10, so the phase60 equation forces Z=0. The phase59 sum must then vanish. Since z+d<10, its second summand is z+d, forcing z=d=0; the first summand is then1. The proposed Lean proof obtains the two exact prefix identities by definitional reduction 和 finishes with omega. The fourth-column corollary reuses accepted erase_last_cell with the same row/coefficient/inlet.

## Source interface

Module: `P196.NeutralNineCap.EightBulkSpliceExtensionObstruction`

Source SHA256: `5405467f45c120da3347f423480139039379f05c4075a10767311bdbfd8c6418` /3972B.

Imports:

- `P196.NeutralNineCap.EightBulkTwoColumnCycles`
- `P196.NeutralNineCap.EightBulkPrefixReturn`

Public audited endpoints, all in `NeutralNineCap.EightBulkSpliceExtensionObstruction`:

- `two_edge_third_obstruction`
- `no_third_extension_of_splice`
- `no_periodic_fourth_extension_of_splice`

Options remain autoImplicit=false, Elab.async=false, maxHeartbeats=4000000, maxRecDepth=1000. The source contains zero saved-table decide+kernel checks, new axiom declarations, sorry or admit. Ordinary closed Fin bounds use by-decide terms.

The accepted metadata import closure contains100 repository pairs plus Std/Lean.PrivateName. The source introduces no hI or alternative domain: its obstruction is stated directly over the fixed parent rows. A later domain consumer must retain its existing hI 和 exact projection identities.

## Discovery custody

One bounded V8 calculation, frozen before execution, inspected only the nineteen third-column carry fibers above each of the304 rows of this one saved parent cycle. It built5776 new extension states, performed5776 new prefix normalizations 和109744 candidate-edge comparisons, recording7245 edges. The selected phase1 fiber6 has842 reachable vertices 和 no positive return path; its forward frontier is empty at phase61. All original clock edges, including303→0, were included.

The original two-column Step certificate, selectors, ranks 和 global graph census were not re-evaluated. The calculation took84ms 和 was invoked once. Exact input/result/program/receipt bytes are preserved. Its graph is discovery evidence only; the Lean proof consumes none of those computed graph bytes.

## Validation boundary

Independent source/API review is recorded separately in the closed packet. Strict Lean compilation, official same-object replay 和 endpoint axiom audits remain root-owned. Existing e353, fa157, conditional8746 和 all original accepted objects remain unchanged.
