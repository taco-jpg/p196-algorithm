# Scalar support for the two phase16 four-cell exclusions

Status: SOURCE_ONLY_UNCOMPILED_UNREPLAYED_UNPUBLISHED.

Source: 7cdd0d3d8b1fb563d68ba6ad19d33cbe64b612b6; 5821 UTF8 bytes; SHA256 ae4f17131b2d7bdba453809bbe0af9d0d8f5e49947723e2786de0f7d724eeee6.

This standalone file imports only Std and uses namespace W20ScalarT240.Terminal16BadFourCells. It contains the exact complete phase14_seventeen_to_eleven helper from e6a2d707f91d6f8c89bf0ae325f480b6b531fc31 and four new private scalar lemmas. Root owns all original-cap adapters. No cap predicate, original-row projection or tail theorem is repeated here.

## New declaration contracts

1. phase15_two_fourteen_ten_inverse: the four supplied phase15 clock-zero equations with outputs17,2,14,10 imply p=11,q=6,r=15,c=0.
2. phase15_eleven_five_one_inverse: the same equations with outputs17,11,5,1 imply p=15,q=12,r=0,c=0.
3. phase14_eleven_six_fifteen_impossible: the supplied phase14 clock-one second/third/fourth equations with outputs11,6,15 imply False.
4. phase14_fifteen_twelve_zero_impossible: the same equations with outputs15,12,0 imply False.

Every lemma assumes exactly p,q,r<=18 and c<=1 plus its displayed output equations.

## Arithmetic reviewed

For the first phase15 inverse, the outer head quotient is1. The second output forces p11 and the inner quotient0. The third output then forces q6 and (r+c)/10=1; the fourth output forces r15,c0. The q9 zero-carry crossing emits9 at the third output, and r9/c1 emits9 at the fourth output; both are explicitly handled in the Lean proof.

For the second phase15 inverse, the second output forces p15 and the inner quotient1. The third output forces q12 and (r+c)/10=0; the fourth output forces r0,c0. The q9/carry1 crossing emits0 at the third output, and r9/c0 emits9 at the fourth output. The proof explicitly retains these boundary cases before eliminating them by the required output.

For phase14 outputs11,6,15, the exact existing second-output lemma gives p3/12. The third output gives q3/12. The fourth high summand is therefore at most4, while the complete low summand remains an arbitrary decimal remainder at most9. The fourth output is at most13, contradicting15.

For phase14 outputs15,12,0, the second output gives p7/16 and the third output gives q5/14. The fourth high summand is therefore at least4. Its low summand stays nonnegative, contradicting output0. No p/q correlation or coefficient9 crossing is discarded by the proof.

## Verification boundary

Complete scalar statements and proof steps were inspected manually. Exact local file readback, declaration identities and the one copied-helper comparison are recorded. No Lean compiler, checker, proof replay, solver, tuple census, archive operation or ref mutation was run. Native correctness remains pending the authorized runtime gate.
