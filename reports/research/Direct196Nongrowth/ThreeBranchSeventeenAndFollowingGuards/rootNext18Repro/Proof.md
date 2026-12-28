# ThreeProfileNextColumnBound

SOURCE_ONLY_UNCOMPILED. The first full18 Lean source and imported audit are unchanged. One author comparison passes144 checks/8 findings; no native execution or global P196 conclusion is claimed.

At the same admissible D/U/R column j<L, assume D and U are nongrowing, the local D→U and U→R maps, lowerD/U/R=0/0/1, reflectedD=1, and that reflectedU and reflectedR are not both1. The conclusion is9≤D_j≤17. Under the returned condition D_j=17, the eleven correlated fields give:
Dback_after=0; U_j=14; lowerD_after=lowerU_after=1; Uback_j=1; Rback_j=0;
R_j=8+Uback_after; lowerR_after=Uback_after;
Uback_after+Rback_after≤1;8≤R_j≤9.

## Exact argument

Let a,b,c be the next reflected D,U,R carry bits. The reflected-one D equation gives10≤D_j+a. Since a≤1, D_j≥9.

If D_j=18, its next lower carry is1. Nongrowth gives U_j=16+a, forcing its next lower carry and current reflected carry to1. The second nongrowth equation gives R_j=12+2a+b, forcing its current reflected carry to1. This contradicts the forbidden pair. Admissibility gives D_j≤18, so D_j≤17.

If D_j=17, the same equations give U_j=14+a, lowerU_after=Uback_j=1, and R_j=8+2a+b. The forbidden pair forces Rback_j=0, hence R_j+c≤9. Thus2a+b+c≤1; nonnegativity and integrality give a=0. Therefore U_j=14,R_j=8+b,b+c≤1.

Writing k=lowerR_after and using lowerR_j=1, the exact lower column inequalities are10k≤9+b≤10k+9. To prove k=b without enumeration, combine10k−b≥0 with9(1−b)≥0 to get10(k−b)+9≥0. Integer rounding gives k≥b. Combining9+b−10k≥0 with9b≥0 gives10(b−k)+9≥0, hence b≥k.

The source reuses three literal helpers from b13f298acc765eb46ca97714cb43e608b5319561. Five helper calls contain27 operands, and the imported audit supplies all18 original arguments. Seven exact quotient interval certificates and the two integral-rounding certificates cover unbounded natural variables; no finite orbit search occurs.

The intended actual application is j=20 after the general D19three profile and the existing adjacent guard argument excluding S19seven. That application is separate; this theorem does not assume a new S20 guard or assert an original196 occurrence.

node Reproduce.mjs rebuilds the exact source and reproduces the source comparison only. Lean compile, kernel replay, full audit and observed axioms remain the existing native365 route's responsibility.
