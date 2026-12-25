# Original A1 backward history

Status: complete Lean source, independent review pending, uncompiled 和 unreplayed.

## Original scope

The endpoint uses only capsB width rows=true, independent b=0/80/160, actual31.take5=[8,10,10,9,13], actual27.take5=[14,13,6,4,6] 和 actual25.take5=[8,12,10,1,1]. The reviewed unique A1 producer supplies width>=8 和 SAME23.take7=[16,11,8,10,9,10,9]. The generic23-fifth9 producer supplies three paired earlier21/22 five-prefix histories. No earlier profile is assumed publicly.

## Exact physical equations

For the first two prior histories, write D=5/14 for actual22 fifth 和 V=2/7 for actual21 fifth, preserving the paired H21(5)=1/0. Actual22 depth6 gives
(F+(D+1)/10)%10+(D+(F+H22(6))/10)%10=10,
hence actual22 sixthF=5/14. Actual22 depth7 gives
(Z+(F+(D+1)/10)/10)%10+(F+(Z+H22(7))/10)%10=9,
hence seventhZ=4/13. Distinct actual H22(6),H22(7) remain separate.

The accepted original20 profile fixes its first three coefficients [12,15,9] 和 H20(3)=0. Original moving20 depth4 fixes fourth3 for target21 third13. Depth5 fixes fifthq=3/12. Depth6 is
(r+q/10)%10+(q+(r+H20(6))/10)%10=V.
Actual20 depth7 和 depth8 retain the full low carry, respectively
(s+(r+q/10)/10)%10+(r+(s+H20(7))/10)%10=actual21sixth,
(x+(s+(r+q/10)/10)/10)%10+(s+(x+H20(8))/10)%10=actual21seventh.

## First prior

For V=2, depth6 forces q=12,r=9,H20(6)=0. Original21's actual high fifth1 和 the actual22 sixth domain give21sixth12/H21(6)=1 or21sixth17/H21(6)=0. The actual20 recurrence then keeps (s+H20(7))/10=0, so depth7 pairs these with s=2 or7.

The s=7 case gives21seventh>=7 from the same20 depth8 equation. Original21 with sixth17,H21(6)=0 和 target22 seventh4/13 instead gives21seventh1/6, a contradiction.

The s=2 case bounds21seventh<=12. Original21 with sixth12,H21(6)=1 gives21seventh11/H21(7)=1 or16/H21(7)=0. Only11 survives. Thus SAME21=[9,5,13,6,2,12,11], H21(5)=H21(6)=H21(7)=1 和 SAME22=[18,11,6,13,5,5,4].

## Second prior

For V=7, original20 depth6 gives sixth4/13; its next output is at least3. Original21's H21(5)=0 和 the actual22 sixth domain give21sixth2/H21(6)=1 or7/H21(6)=0. The former is excluded by the original20 lower bound. With sixth7, the actual21 seventh equation leaves seventh2/H21(7)=0/target22seventh4 or seventh6/H21(7)=1/target22seventh13. These remain paired with SAME22 fifth14/sixth14.

## Third prior

The third generic prior has21=[9,5,17,11,12],H21(5)=0 和22=[18,11,15,4,5]. The shared V12/13 predecessor API, specialized at V=12, supplies SAME20=[12,15,9,7,13,8/17]. Its next output is at least7, retaining the entire low modulo summand. Actual22 sixth is5/14; original21's low carry1 和 H21(5)=0 then force21sixth2/6. This contradiction removes the third prior without selecting H20(6).

## Result 和 verification boundary

The original A1 hypotheses therefore retain exactly the three stated necessary21/22 histories: first21 ending12,11 with all three high carries1; second21 ending7,2 with all three carries0; or second21 ending7,6 with H21(5)=H21(6)=0,H21(7)=1. Their paired22 prefixes are retained literally. This does not claim independent realizability, a whole-A1 exclusion or P196 resolution. No H26(6) is chosen.

Ten helper declarations match complete prior bodies exactly. Fifteen bounded symbolic lemmas, two actual-row adapters 和 one public composition are new. All ninth-coefficient crossings remain in the scalar equations until the actual target excludes them. No odd23 tail theorem, census, solver, compiler, canonical replay, archive or ref action was used. Original symbolic argument b540cf26c8bbf70736e2f270e277a34e137f7e18 is preserved.
