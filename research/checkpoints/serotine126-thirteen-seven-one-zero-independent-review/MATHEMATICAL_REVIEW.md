# Independent review of ThirteenSevenOneZeroObstruction

The paired source eed93156259a9790f5a80096b176e46bd9bfc06f passes source, mathematical, and API review. No source correction is requested. Native compilation, same-object official replay, and the complete imported audit remain pending.

## Correlated local contradiction

Admissibility bounds the terminal carry by one. If that carry were one, the existing growing-outer calculation would bound output column zero by ten. The required output thirteen therefore forces terminal carry zero.

The ordinary nongrowing cell relation retains the current low inlet, reflected inlet, next low carry, and next reflected carry. Applying it successively to the same row gives:

| Output column | Required output | Predecessor coefficient | Low inlet → next low | Reflected inlet → next reflected |
| --- | --- | --- | --- | --- |
| 0 | 13 | 6 | 0 → 0 | 0 → 1 |
| 1 | 7 | 13 | 0 → 1 | 1 → 1 |
| 2 | 1 | 10 | 1 → 1 | 1 → 0 |
| 3 | 0 | impossible | 1 → unknown | 0 → unknown |

The new second-column lemma follows from x≤18, a=x/10, 1=(x+b)/10, and 7+10(a+1)=2x+b. The quotient gives x≥9. The a=0 case is incompatible with emission; a=1 forces x=13 and b=1.

For the next column, a=(x+1)/10, 1=(x+b)/10, and 1+10(a+1)=2x+1+b force a=1, x=10, b=0. Thus the last cell really has low inlet one and reflected inlet zero.

For that final cell, the reflected quotient zero gives x+b<10. If the next low carry a is zero, the emission equation 10a=2x+1+b has a positive right side. If a is one, x=9 and b=0 are forced by the quotients, but the output is then nine rather than zero. This explicitly retains the familiar x=9 wrap corner and shows why it cannot satisfy the required final output.

All calls share the same p and L. No adjacent carry is chosen independently. L≥4 is enough for every column and reflected-index bound, including L=4 itself.

## Canonical wrapper and exact API

The reused predecessor helper chooses the actual preceding canonical row, derives admissibility, compares its represented successor's canonical decimal width with the caller's W, and transports the full folded column relation. The guard k>0 supplies the predecessor time. W≥5 and nextWidth≤L+1 give L≥4.

The wrapper composes each of the four actual nextColumns equalities with the corresponding target-column equality and applies the local contradiction to that identical predecessor. The public types retain eight local callers and ten actual callers. The explicit imported audit has all arguments in order; both source axiom commands occur inside the namespace.

The exact untrimmed source and audit type spans have different leading layout. Their trim-only canonical full types are byte-identical, and the report preserves both raw maps and all hashes rather than asserting raw equality.

## Reuse, independence and limits

Six private declarations are byte-identical to the specified 02bcc and e830 donors. Their genuine prior source reviews are reused. The reviewer previously contributed shared helper material, so the report does not claim new independent proof credit for those copies. The three new scalar proofs, local chain, wrapper, and full interfaces were reviewed directly. Only accepted Foundation is imported; native acceptance of either source donor is not inferred.

The source removes the exact positive-time prefix [13,7,1,0]. A future consumer of the affine growing-b0 family must still supply its same row, positive time, and width. This review proves no occurrence or global196 result.

Seventy-seven static/API checks pass, with fourteen separate mathematical/interface findings. The author's 228 finite scalar assignments were read as existing diagnostic evidence and were not rerun. The reviewer's initial multiline-end-of-line scanner was corrected transparently; its two apparent application failures were scanner errors, and no production source changed.
