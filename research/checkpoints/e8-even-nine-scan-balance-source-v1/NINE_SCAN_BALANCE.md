# Actual even-edge nine balance

Status: SOURCE ONLY, UNCOMPILED. The frozen Adjacent18 provider remains unchanged and is a pending import.

## New consequence

On one SAME positive 304*k return, suppose phase7 has the actual pair 9,9 at complete-row positions 8+r+1 and 8+r+2, with its actual low scan zero at 8+r+1 and actual high scan zero at 8+r+3. For r+2<width, the actual phase6 coefficients and carries satisfy

`A6[8+r] + 9*H6[8+r+2] = A6[8+r+2] + 9*L6[8+r+1]`.

The second endpoint attaches this balance to the nine branch of the unchanged odd7 pullback from a supplied phase8 pair 18,18. It retains the eighteen alternative and the crop offset +1. It does not assert that either pair occurs.

## Why actual scans add information

The isolated even-edge scalar equations allow an exceptional source triple 9,9,9 with opposite outer bits. The physical scan inductions remove precisely this exception.

For low zero/high one, follow the source nines left. The phase6 full row begins with zero, so this cannot remain a prefix of nines. The first source coefficient below nine creates a target coefficient at least ten; its actual low carry becomes one and passes through the target nines. This contradicts the required actual phase7 low zero.

For low one/high zero, follow the source nines right. The actual phase6 reverse inlet at the complete-row end is one. A final high zero cannot pass that boundary. The first coefficient below nine again creates a target coefficient at least ten, now forcing the actual reverse scan one. This contradicts the required actual phase7 high zero.

Both inductions use the complete source and target rows, actual successor recurrences, and bounded target scans supplied by the SAME phase7 edge. Neither proof identifies input scans with output scans or chooses new carry witnesses.

## Existing API boundary

The inspected accepted CarrySeparation Paired interface assumes equality of the complete forward and reverse traces of two comparison rows. It does not infer that equality from an actual phase6-to7 edge. NineWireCore.beAt_step assumes complete-row reversal symmetry, which is not a premise of this E8 return. The new proof therefore uses the accepted LocalColumns successor recurrences directly.

## Limits

The scalar [4,5,4] source with zero outer bits still gives target 9,9 and satisfies the balance. The source does not exclude that branch, claim a physical realization, supply a phase1 sixValue block, shorten the original period, or prove an all-width obstruction. Native elaboration, strict compilation, replay and axiom audit remain outstanding.
