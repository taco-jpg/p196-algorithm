# M190: complete incoming cover for actual [9,12,4+9u]

This is source-only, uncompiled work. The current row has a canonical representation at clock k, width W>=5, with u<=1. The public cover keeps one SAME canonical predecessor at k-1, its exact nextWidth, and every column of the pointwise join. All three modes remain.

## Nongrowing

The cell equations give [4,16,1+5u], low carries[0,0,1,0], high[0,1,0,1-u]. Reflection excludes L4. At L5, center parity forcesu1 but the carry overlap requiresu0, so L>=6. At L6 the central carry overlap forcesu1. Foru0 the fourth output is at most17.

## Growing with u0

The head is18, with low first carry1. The corrected first reflected emission gives [18,3+9a,1+9b], with all three bits a,b,c retained, low[0,1,a,b], high[1,a,b,c]. The fourth output lies between1-b and11-b. Reflection forcesL>=5. AtL5 the middle column forcesb1, the overlapping carry givesc=a, and fourth=4. AtL6, c=b and fourth=2. No arbitrary bit value is discarded.

## Growing with u1

The exact third emission forces[18,3,9], low[0,1,0,0], high[1,0,1,1]. Reflection, odd-middle parity and the central carry overlap excludeL4,L5,L6 respectively. ThusL>=7. Fourth<=9; atL7 it is even and<=8; atL8 it is<=8.

The accepted GrowingNineUpperCutBoundary theorem applies at predecessor index2: value9, low carry3=0 and reflected carryL-3=1. It returns carry(nextColumns p L)((L+1)-3)=0. The accepted carry_congr_upto theorem transports this through the full SAME hpjoin, after L+1=W, giving the explicit public current-row carry(columnSum d W)(W-3)=0. This is an accepted API application, not a repeated boundary proof.

## Actual width and clock

Both nongrowing and growing modes imply W>=6. The accepted numeric196 canonical width bound then gives k>=5. The growingu1 arm has W>=8 and k>=9. A second public corollary records W=6 => u=1 or fourth=4. Generic short-width correlations are retained; no generic admissible row is asserted to occur on the actual196 orbit.

## Alignment with corrected TenTwo

When this cover is applied to C189's SAME growing predecessor, this theorem's current W is exactly C189's predecessor width L, and its current clock is exactly C189's k-1. The public reflected carry(W-3)=0 therefore matches C189's v. A later full-history consumer may use C189 u1/v1 to exclude this incoming growingu1 arm and retain the NG[4,16,6] arm. No additional composition theorem is claimed in this packet.

## Reuse and evidence

Eleven complete utility declarations are literal from source001e, with exact ranges and pins. Only accepted Foundation and GrowingNineUpperCutBoundary are imported. Accepted PrefixObstruction and Actual196WidthElevenProfile interfaces were inspected for reuse; they do not by themselves supply the requested short-width6-9 actual-prefix exclusion, and are not imported or re-proved here. One new bounded scalar diagnostic checked760 assignments with111 eligible rows and0 discrepancies. It is not a Lean proof, orbit search or occurrence result; it is not rerun by author reproduction.
