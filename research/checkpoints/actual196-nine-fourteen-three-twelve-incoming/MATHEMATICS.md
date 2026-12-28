# Actual nine-fourteen third3/12 incoming history

Status: SOURCE_ONLY_UNCOMPILED. This is proposed Lean source with a complete imported audit. Author checks, independent source/API review and kernel/native acceptance are separate; P196 remains undecided.

## Same predecessor and exact alternatives

For a supplied canonical orbit196 row d at clock k and width W>=5 with exterior [9,14,3+9a,7+9b], a,b<=1, the new endpoint constructs one canonical predecessor p at the actual clock k-1. Its complete nextColumns join equals the supplied d at every index below W. Both incoming width cases are retained.

| Predecessor branch | Width | Prefix | Low carries 0..4 | Reflected carries L..L-4 |
| --- | --- | --- | --- | --- |
| Nongrowing | L=W | [4,17,1+4a,3+10a+5b] | [0,0,1,0,a] | [0,1,0,a,1-b] |
| Growing | L+1=W; a=1 | [18,5+9u,7+9v,9b+9w] | [0,1,u,v,w] | [1,u,v,w,t] |

All u,v,w,t are bounded by1. In the growing case, b=0 implies w<=v and w<=t; b=1 implies v<=w and t<=w. These are correlations on the same source row, not independent freely chosen carry ports.

## Direct carry equations

The nongrowing first two outputs9/14 give source4/17 and low/high incoming ports1/0 at the third cell. The third output3+9a then gives source1+4a, low0 and higha. Its fourth cell gives source3+10a+5b, lowa and high1-b. The new proofs split existing bounded bits and use the full NgCell quotient and emission equations.

For growing head9, the literal head helper gives source18 and low carry1. The literal second-output14 helper gives source5+9u and lowu. The retained third-output interval4..15 forces the original a=1. The exact third emission12 then gives source7+9v and lowv. The fourth emission7+9b gives source9b+9w and the two conditional carry relations.

The two source9 fourth cases are distinct and both remain: (b,w)=(0,1) forces v=t=1, while (b,w)=(1,0) forces v=t=0. The endpoint does not discard either wrap. Native117 supplied a bounded direct-algebra check of this single scalar statement; that consultation is not an independent source review or a compiler result.

## Actual width boundaries

Admissible reflection excludes predecessor widths4,5,6 using the same four source columns. Hence L>=7. At L=7 the central source column is even: nongrowing forces b=1; growing forces w=b. The growing reflected port L-4 is the same index3 as lowv, so t=v. No nonoverlap assumption is imposed on the ports.

## Full Task43 composition

The second endpoint consumes the complete Task43 return theorem with raw type4664 bytes. A single exact reversible frame adds the full new predecessor interface inside its existing first-growing disjunct. The original p@(k-1), L=W-1 and original a,b,c remain. The new q is canonical at ((k-1)-1), with N=L or N+1=L and all-index join to that same p.

The entire original nongrowing continuation is returned unchanged, including its actual q/r/s rows, all strict clocks, widths, maps and the separate terminal-growing bits. The complete new type is6625 bytes, a1961-byte extension. Both full types and the exact forward/inverse frame are in TYPE_EXTENSION.json.

## Dependency and verification scope

Fifteen complete helper bodies are literal from the held Task24 source4fe9e670; its genuine123/0 report is separate. The current Task43 sourcec6b70837 has author205/0 and remains source-only. This module imports Task43 plus the accepted Foundation and Prefix; the minimal future unaccepted closure is two modules/five endpoints. Copied helper sources do not add Lean imports. No existing accepted proof was replayed; no native, original, ref or workflow action was performed.

The remaining mathematical problem is the retained earlier-history alternatives. This packet provides necessary actual histories and a precise reduction; it does not prove nonoccurrence of the original [10,4,8,10] family or resolve P196.
