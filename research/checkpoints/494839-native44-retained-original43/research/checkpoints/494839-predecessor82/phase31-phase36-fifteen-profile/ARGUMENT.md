# Original31 prefix with phase36 fifth15

Status: SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_UNCOMPILED_UNREPLAYED

## Original hypotheses

The public theorem assumes original caps, b=0/80/160, actual31.take5=[8,10,10,9,13], 和 actual36 fifth15. It introduces no selected A/B history, width premise, or free carry. Accepted WidthSix supplies width>=6; the exact b711 public carry endpoint supplies actual H31(5)=0.

Write D=actual31 sixth, X=actual32 sixth, Y=actual33 fifth, Z=actual34 fifth, T=actual35 fifth. Every c below is the actual high carry at the stated depth.

## Actual row equations

The original31 depth5 edge fixes actual32.take5=[18,1,2,0,7]. The original32 moving depth5 edge gives actual33.take4=[10,3,2,7] for both actual H32(5) bits. Its depth6 edge gives
X%10+(7+(X+H32(6))/10)%10=Y.
The source bound X<=18 和 inlet bound H32(6)<=1 give Y>=7.

Put E=H33(4), K=14+E. The actual33 depth4 edge fixes actual34.take4=[1,7,4,K]. The actual33 depth5 edge 和 recurrence give
Y%10+(Y+H33(5))%10=Z, E=(Y+H33(5))/10.
E is an actual bit. The original34 depth4 edge fixes actual35.take4=[6,8,11,K%10+5] for both actual H34(4) bits.

The actual34/35 depth5 equations are
(Z+1)%10+(K+(Z+H34(5))/10)%10=T,
(T+1)%10+(T+H35(5))%10=15.
The low inlets equal1 for both K14/15; these equalities are derived from the complete original prefixes.

## Backward restrictions

The final equation forces T7/17 with H35(5)=0. Since K14/15 和 the actual34 quotient is0/1, the preceding equation excludes T17, retains T7, 和 gives either K14 with Z2/11, or K15 with Z1/10.

The actual33 recurrence is essential: E0 makes Y7..9 和 cannot emit Z2/11, including the Y9/H33(5)=1 crossing. E1 leaves precisely (Y,H33(5),Z)=(10,1,1) or(15,0,10). Thus K15 和 actual35 fourth10.

The moving32 equation then pairs Y10 with X3/12, 和 Y15 with X8/17. Actual H31(5)=0 gives (D+H31(6))/10=0. The original31 depth6 output is (D+1)%10+(D+H31(6))%10=X, leaving the four correlated tuples
(D,H31(6),X,Y,H33(5),Z,T,H35(5)):
(1,0,3,10,1,1,7,0),
(3,1,8,15,0,10,7,0),
(5,1,12,10,1,1,7,0),
(8,0,17,15,0,10,7,0).

No actual H32(5), H32(6), or H34(5) bit is selected in the public result. All relevant coefficient9 crossings remain in the scalar cases until the actual recurrence excludes them.

## Verification scope

The complete Lean source has six exact structural helper copies from07891, seven new isolated scalar lemmas, 和 one actual original-row adapter. It imports only five existing accepted modules. The copied source is provenance only, not an imported unverified theorem. Native compilation, kernel replay, endpoint audit, 和 independent full source review remain pending. This profile alone excludes no whole A/B/R5 arm.
