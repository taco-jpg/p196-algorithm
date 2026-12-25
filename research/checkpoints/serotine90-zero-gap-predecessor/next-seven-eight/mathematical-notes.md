# Marker four, next coefficient seven/eight: joint-port derivation

Claim: p196-r90-four-marker-next-seven-eight-joint-ports, fence1; Serotine5960.
Module: P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight.
Sole import: accepted ZeroGapMarkerNeighbourRestrictions.
Ordered intended audits: four_marker_next_seven_eight_support; physical_four_marker_next_seven_eight.
Complete source: e7a7648e07e6e864ac50ecd7aa5174eb8fd8cb1d,14974 UTF-8 bytes,341 split lines.
Earlier complete scalar partial: ef06f9cb920a82621d3cf4a0beb6f5bc0bbfcb92.
Prior-work audit: af1c5c514480132479f365b752f3465c79eef6e8.
Native/compiler/replay/audit execution:0. Ref mutations:0. Status: complete source-only draft; full independent source review pending. Scalar partial already has independent source/API PASS.

## Shared physical coordinates

The original q,g,e,h,k,m 和 widths remain literal actual nextColumns/nextWidth rows.
Assume the existing source prefix, j>=6, first low q_j=4, two growths, three zero terminal carries, globally low m, 和 E=e(j+1) in{7,8}.
At cut j+2:
a=c_e(j+2), b=c_h(j+2), c=c_k(j+2);
delta=c_e(N-(j+2)), epsilon=c_h(N-(j+2)), zeta=c_k(N-(j+2)).
The outputs are H1=h(j+1), K1=k(j+1), M1=m(j+1).

## Existing theorem reuse

The accepted marker_neighbour_restrictions is called with its identical19 Nat parameters 和 complete original hypothesis block. Its marker-four conclusion supplies alpha=0,beta=gamma=1,H=K=M=9. The accepted finite domain result E in{4,7,8} is not reproved.

For E7/8 the existing quotient/emission equations reduce to:
a=0, b=H1/10, c=K1/10,
H1=2E+delta,
K1+10(b+1)=2H1+epsilon,
M1+10(c+1)=2K1+zeta,
(K1+zeta)/10=1, M1<=9,
with delta,epsilon,zeta each<=1.
Since14<=H1<=17, b=1.

## New necessary joint support

| Branch | Low carries a,b,c | High carries delta,epsilon,zeta | H1,K1,M1 |
| --- | --- | --- | --- |
| E7,delta0 | 0,1,0 | 0,1,1 | 14,9,9 |
| E7,delta1 | 0,1,1 | 1,epsilon,zeta | 15,10+epsilon,2*epsilon+zeta |
| E8,delta0 | 0,1,1 | 0,epsilon,zeta | 16,12+epsilon,4+2*epsilon+zeta |
| E8,delta1 | 0,1,1 | 1,0,zeta | 17,14,8+zeta |

Every displayed epsilon/zeta remains the actual physical carry, bounded by1. This is necessary support; it does not assert that every retained assignment extends to a complete physical word or actual196.

The E7/delta0 high-carry equation forces epsilon=zeta=1. The E8/delta1 final-low bound forces epsilon=0. The proof splits only E7/E8 和 the actual delta bit. It adds no finite transition table, graph census, inverse query or numeric orbit computation. The four families received independent algebra review PASS from zero_gap_review. The complete scalar source subsequently received source/API PASS; its byte-identical prefix is retained in the full module.

The public predicate NextSevenEightSupport records all six carries 和 all three correlated outputs. The complete module contains both proofs without placeholders 和 exactly two axiom-print endpoints. The final literal-q adapter binds every support field to existing physical ports 和 equations; no State21 assumption is introduced.

## Exact literal physical adapter

The original q prefix is9,9,10,9; q is admissible at its complete widthL, j>=6, j<L-4, qj<=8, q is9 on[4,j), 和 qj=4. The actual rows are
g=nextColumns q L, W=nextWidth q L,
e=nextColumns g W, N=nextWidth g W,
h=nextColumns e N, k=nextColumns h N, m=nextColumns k N.

The endpoint retains the three actual zero terminal-carry premises for e,h,k and the globally low m premise. Its additional branch premise is precisely e(j+1)=7 or8. The result explicitly retains carry q L=1,W=L+1,carry g W=1,N=L+2 alongside NextSevenEightSupport on these literal rows.

The original two-growth APIs derive the e prefix1,0,10,0,10, its neutral9 strip, 和 e_j=q_j=4. The accepted physical_marker_ports theorem gives the six actual ports atj:
e low1/high0, h low0/high1, k low0/high1.
The new private adapter reads the original folded_carry_transition 和 next_column_no_overflow equations atj 和j+1. No q/g inverse calculation or independent carry witness is introduced.

Every emission equation first exposes the literal h/k/m row before alias rewrites. The actual clocks for h 和k are similarly normalized before admissibility transport. Only the two index identities
N-1-j=N-(j+1),
N-1-(j+1)=N-(j+2)
are used to identify the inward carry arguments. All11 scalar bit bounds follow from carry_bounded on e,h,k at indices<=N. Globally low m supplies the two scalar inequalities atj 和j+1.

The accepted scalar call has exactly the original19 parameters in their original order. The new scalar result then yields the public physical tuple without projecting away carry/output correlation.

## Consequence and boundary

In every retained seven/eight family, carry h(j+2)=1. Hence the prior State21Ports zero-low condition at this same cut cannot simply be assumed. This is a direct source-level consequence of the new support predicate, not a separate theorem or graph classification.

The result does not choose e(j+1)=4 for the selected actual K4 consumer; it covers the two remaining source-four alternatives conditionally. Source marker7 和 the empty-collar j5 branch remain outside this module. Necessary support does not assert complete-word realizability, actual196 reachability, or a first-hit exclusion.

The complete scalar prefix matches the earlier independently reviewed partial byte-for-byte. Existing accepted sources and the frozen OriginalCentre ce7d8e92 remain unchanged.
