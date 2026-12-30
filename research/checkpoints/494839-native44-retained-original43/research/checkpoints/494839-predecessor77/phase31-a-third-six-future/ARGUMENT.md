# Original A3 R6 common future
Status: complete Lean source; independent full review, compilation, SAME-object replay 和 endpoint axiom audit pending.

## Fixed scope
Original capsB width rows, independent b=0/80/160, actual31.take5=[8,10,10,9,13], actual27.take5=[14,13,6,4,6], actual25.take5=[8,12,10,5,11], actual23 seventh6. Q(s)=rows[b+s], a(s,i)=Q(s)[i], c(s,k)=highCarry(b+s,Q(s),k). The SAME rows 和 carries occur throughout. No extra width, supplied outside carry, transplanted phase, altered W20 clock, or missing239→0 edge.

## Common phase25 source
The reviewed SixNineCut refinement retains two necessary histories with actual23 eighth4 or8. BOTH have a(25,6)=12. Existing Remaining tuple selects a(25,5)=11,c(25,6)=1,a(26,5)=4. Existing AForward selects a(27,5)=7,c(27,6)=1. Therefore actual25.take7=[8,12,10,5,11,11,12] 和 actual27.take6=[14,13,6,4,6,7]. Width10 is internal.

## Actual25--28 equations
Let f=c(25,7), Z=a(26,6), g=c(26,7), T=a(27,6), c=c(27,7), U=a(28,6), d=c(28,7), F=a(29,5). Each boundary carry is an actual partial-edge carry with bound1. The source prefixes force:
- Z=(12+1)%10+(12+f)%10.
- T=Z%10+(4+(Z+g)/10)%10.
- (T+c)/10=1 from actualc(27,6)=1.
- U=T%10+(T+c)%10.
- F=(U+1)%10+(15+(U+d)/10)%10.

Splitting only four carry bits proves (Z+g)/10=0 和:
1. f=0,Z=5,T=9,c=1,U=9,F=5+d;
2. f=1,Z=6,T=10,U=c,F=6+c.
The adapter obtains these equations from actual25/26/27 stationary partial edges 和 actual28 moving partial edge. It also obtains actual26.take6=[17,5,1,12,3,4], actual28.take6=[9,7,13,8,12,15], c(26,6)=0.

## Full-edge phase29 consequence
If F=5, only branch1 survives, d=0 和 U=9. Actual28.take7=[9,7,13,8,12,15,9]. At each independent b, actual28 has leftLow=clock=advance=1. Source lowCarry atdepth7 is1 by direct normalization; source highCarry atdepth7 is0. Apply accepted MovingNineTail.moving_nine_tail_impossible to the FULL original28 edge, source depth7 和 target29 depth6. This excludes c(29,6)=0. The actual29 partial edge bounds c(29,6)≤1, so c(29,6)=1.

## Verification boundary
The original six structural helper declarations exactly match 8c091d043280adfdb87f825aab1b7702fba81f04. The scalar, adapted actual25--29 proof 和 two original-A3 public consumers are new source. No sorry, admit, custom axiom or native_decide. No compilation or replay is inferred from review. No original archive or existing object has been recomputed. Existing depth10/11 nonempty relaxation is unchanged; this theorem imposes full actual carry compatibility missing from that relaxation. Neither branch existence nor whole-cap exclusion follows here.

## Private API correction
Independent full review identified caps_edge as private in PrefixWindowCaps. The corrected source adds its exact339-byte accepted helper locally (SHA256539fe2a39ca4b3aa29445ab2ebdb3d53fa64c21afe0f3b7bdba8e7ba15df7db8), using the already saved identical85c545 copy. All existing declarations, public statements, imports 和 options remain unchanged. Seven copied helpers/11 total declarations now compile-candidate; native execution remains pending.
