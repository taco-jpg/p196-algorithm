# Necessary incoming row for [2,4,18]

Status: complete Lean draft; strict native compilation remains pending. The independent source/API review VR48 covers the exact selected source and full7 audit. It does not claim a native result or independent review of the later construction metadata.

## Statement

For the same supplied admissible p, physical edge p -> target, and target prefix [2,4,18], the edge is nongrowing. Both widths agree and are at least six. The same source p has prefix [1,2,9], with carries at 1,2,3,L-1,L-2,L-3 all zero. The conclusion retains every caller premise. No existence of such an edge or original196 occurrence is asserted.

## Argument represented by the Lean source

Admissibility of the target and the unequal prefix coefficients first give target width at least five. The physical width relation then gives source width at least four.

If the edge grows, the outer equation and reflected carry relation force source head11 and low carry1. Let X be its second coefficient, H its reflected first carry, J its reflected second carry, and K its second low carry. The same physical second-column equation gives 4+10K=X+2+H, with K=(X+1)/10 and H=(X+J)/10. The only rows are (X,H,K)=(2,0,0) or (11,1,1); both retain J in{0,1}. In the third emitted column, the first residue is at most9 and the reflected residue is at most3. This contradicts the supplied third18. This bounded row check is supplemental data; the Lean private theorem establishes the scalar implication by arithmetic proof.

The edge is therefore nongrowing and its widths agree. Apply the already accepted even_no_overflow_inverse successively at i=0,1,2 with a=1,2,9. These yield source prefix[1,2,9] and all six zero ports. Each application uses the zero ports established by the preceding application.

The remaining source width5 would make index2 central. Original admissibility requires an even central coefficient, contradicting source coefficient9. Thus both equal widths are at least6.

## Reuse and remaining obligation

The minimal project closure is exactly the original Foundation, PrefixObstruction, PhysicalTransport and this new module. Three private helper declarations are copied literally from the preserved abdf donor alias; that donor is not an import and gains no new acceptance credit. The three even inversions reuse the existing public theorem without reproving it.

This is the next incoming edge after the [4,9,16] branch forces [2,4,18]. Connecting another canonical predecessor in the original196 attachment, retaining its complete prior record and clocks, remains a separate consumer obligation. The other [2,7,8] branch is assigned separately.

Strict Lean compilation, original kernel replay and imported full7 type/axiom audit remain required before calling this a Lean-verified theorem.
