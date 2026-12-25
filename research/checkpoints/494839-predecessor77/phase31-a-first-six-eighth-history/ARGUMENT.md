# A1 original23 eighth6: proposed unique ninth history

Status: complete source01a30d4fabed5396ff3331a799fcf17ef69c2a42, independent source review pending, uncompiled 和 unreplayed.

Premises remain original caps, b in {0,80,160}, original31.take5=[8,10,10,9,13], original27.take5=[14,13,6,4,6], original25.take5=[8,12,10,1,1], plus actual original23 eighth=6.

Reviewed ed63 fixes original21 eighth11/H21(8)=0, original22 eighth2, original23 H23(8)=1, original24 eighth14, original25 seventh4/H25(7)=1. UniquePrior85c 和 FirstUnique d8b supply the same-row prefixes.

The same original20 chain used in ed63 has eighth3/12. Its depth9 output11 forces actual20 ninth8/17. Width9 would select b=160, actual20 tail8 和 original21 tail16; that contradicts actual H21(8)=0. Thus depth10 is available. Its high summand gives original21 ninth n>=7.

Let c=H21(9), y=original22 ninth, d=H22(9), x=original23 ninth, e=H23(9), v=original24 ninth, k=H24(9), F=original25 eighth, f=H25(8).
Actual21 和22 give
(n+c)/10=0,
y=(n+1)%10+(n+c)%10,
x=y%10+(2+(y+d)/10)%10.
With7<=n, c,d<=1, this yields x<=12; equality12 forces n=9,c=0,y=9,d=1. The n9/c0 crossing produces y9 和 is retained.

Actual H23(8)=1, actual23 clock0/low0, 和 actual24 clock1/advance1/low1 give
(x+e)/10=1,
v=x%10+(x+e)%10,
F=(v+1)%10+(14+(v+k)/10)%10.
Since H25(7)=1 gives (F+f)/10=1, e,k,f<=1 和 x<=12 force x=12. In particular x9/e1 produces v9; either v9 crossing emits F4/5, so it is excluded by the actual H25(7), not discarded beforehand.

The actual original22 ninth is now9, its low carry at depth9 is0 on prefix[18,11,6,13,14,14,13,2,9], 和 its actual H22(9)=1. At even22 the accepted full-edge stationary dual theorem therefore excludes actual H23(9)=1. Boundedness gives e=0, so v=4,F=9,f=1.

The public conclusion is a unique paired original21..25 ninth/eighth history, with width10 derived internally. H26(6) remains unspecified. The stationary theorem is applied only at original even22, on the complete original edge; no odd23 tail inference is used.

## Exact original clock/API binding

Accepted Spec de7351243e4138128234e625253cd72c0a45e6e8 defines clock t = if t%2=0 then1 else0. Hence b+22 has clock1/advance0 at every permitted b. The full accepted dual theorem is StationaryNineTail0364ed03dc367c9e412d96e45dea5b706295d650; no clock substitution is performed. Its actual source22 leftLow(t,cut t)=1 is computed separately; normalization of [18,11,6,13,14,14,13,2,9] gives lowCarry22(9)=0.

## Public prefix result

The same original rows are forced to21.take9=[9,5,13,6,7,7,6,11,9],22.take9=[18,11,6,13,14,14,13,2,9],23.take9=[16,11,8,10,9,10,9,6,12],24.take9=[14,3,18,1,0,1,9,14,4],25.take8=[8,12,10,1,1,11,4,9]. Actual H21(8)=H21(9)=0,H22(9)=1,H23(8)=1,H23(9)=0,H25(7)=H25(8)=1. This is conditional on original23 eighth6, with no extra width or carry premise and no whole-A1 exclusion.

## Source provenance

Twelve complete helper bodies are exact307b copies; caps_edge is an exact b739 copy. Five new scalar lemmas, one explicitly adapted original20 adapter 和 one full public actual-row adapter complete20 declarations. The unused getD_from_take helper was removed before final source freeze; its original draft d053 is preserved. Nine direct imports comprise six accepted modules 和 three source-reviewed native-pending modules.
