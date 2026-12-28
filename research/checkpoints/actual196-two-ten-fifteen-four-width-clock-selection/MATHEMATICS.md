# Actual [2,10,15,4]: stronger width 和 clock selection

Status: SOURCE_ONLY_UNCOMPILED. This packet contains the actual Lean source 和 full imported audit. Independent review 和 native compilation remain open. P196 is undecided.

The input is unchanged: canonical decimal digits d for orbit196 at clock k, W>=5, 和 folded-column prefix [2,10,15,4]. These are column sums, not individual decimal digits.

The complete2098-byte parent type is retained literally. Its SAME p at k-1 has widthW 和 prefix[1,5,7,12]; its SAME q at (k-1)-1 has widthL with L+1=W 和 prefix[10,4+9a,3+9b,18]. The bits a,b obey a0=>b1. All existing carry lists, joins, admissibility, width bounds, selection facts 和 clocks are returned unchanged.

## Three exhaustive SAME-q branches

| Branch | Existing actual source used | Consequence at q | Consequence at original clock |
|---|---|---|---|
| a=0,b=1 | Fixed4efb full [10,4,12,18] frontier | L>=9, qclock>=13 | k>=15 |
| b=0, hencea=1 | Existing fae parent field from321326 | L>=11, qclock>=17 | k>=19 |
| a=1,b=1 | Separate256d actual width-ten consumer | L>=10, qclock>=15 | k>=17 |

The proofs invoke the existing full theorem on the SAME q. They do not choose a new predecessor or infer an actual orbit from physical admissibility. Natural subtraction is handled by omega on the exact clock expression (k-1)-1.

The cases give L>=9, W>=10 和 k>=15. If W=10, then L=9, so botha1 branches contradict their respective width bounds; thereforea=0,b=1. If W<=11, thenL<=10, so b=0 contradictsL>=11; thereforeb=1.

The source appends exactly209 bytes to the parent's raw type. It exposes one complete-history endpoint 和 one minimal W>=10/k>=15 endpoint, both with the same original9 callers.

## Projection fidelity

The a0 imported theorem is unpacked into43 outer tuple fields; its13<=qclock field is extracted without entering either retained disjunct. Its nested branch witnesses are not mistakenly flattened. The sibling256d consumer uses the documented60-field full unpack; only its final two bounds are projected. The main proof keeps all45 items of the old parent unpack 和 returns them before the7 new items. No old claim is removed.

No numeric orbit suffix, scalar census, accepted proof, old checker, original log, parser, archive, or native process is executed by this source construction. The separate W7 numeric argument belongs to R134's fixed256d source; this packet imports its public theorem.
