# Original A1 earlier-history continuation

Status: symbolic source-work argument; full Lean adapter is not yet authored. Native repair/component work takes priority. No compilation, replay, census or accepted result is claimed.

Premises stay exactly original caps, independent b=0/80/160, actual31.take5=[8,10,10,9,13], actual27.take5=[14,13,6,4,6], actual25.take5=[8,12,10,1,1].

Use exact public A-low source4c112a3e66d67be3a883550aef813c22f484ebe6 and A-forward sourceb7dd950c4516ce03cdd93556bf2f31b2f977e107. They give width>=7, actual25six T=10 or11, H25(6)=0, and the low/high original23/24 histories.

## Excluding the high actual24 history

The high history has actual24.take6=[14,3,18,10,9,10], actual23.take5=[16,11,8,15,9], H23(5)=0.
Actual23 depth6 forces its sixthF=4 and H23(6)=1. The actual moving24 depth7 equation is
(G+1)%10+(10+(G+H24(7))/10)%10=T.
Since T=10/11, G<=18 and H24(7)<=1, it forces T=10 and G=18.
But actual23 lower carry before its seventh is0. Its actual seventhR obeys
R%10+(R+H23(7))%10=18,
while (R+H23(7))/10=H23(6)=1. With R<=18 and H23(7)<=1 this is impossible. The valid R=9 crossing is retained and emits9, not18.

## Low actual24 history

Actual24.take5=[14,3,18,1,0], actual23.take5=[16,11,8,10,9], H23(5)=1. The source24 sixthS is1 or10.

The actual23 depth6 equation and H23(5)=1 yield:
S=1: actual23 sixth10 and H23(6)=0;
S=10: actual23 sixth14 and H23(6)=1.

The actual24 depth7 equation is
(G+S/10)%10+(S+(G+H24(7))/10)%10=T.
Its bounded cases retain:
S1,T10,G9,H24(7)0;
S1,T10,G18,H24(7) unspecified;
S1,T11,G9,H24(7)1;
S10,T10,G18,H24(7) unspecified.

For S1, the actual23 seventh equation has lower carry1 and H23(6)=0.
G9 gives actual23 seventh4 or9, each with H23(7)=0.
G18 gives actual23 seventh8,H23(7)=1.
For S10,G18, the corresponding actual23 equation gives seventh18,H23(7)=1.

## Excluding actual23 seventh4

Use the exact source-reviewed ec07 actual23-five predecessor theorem. All three actual22 profiles remain:
[18,11,6,13,5], [18,11,6,13,14], [18,11,15,4,5].
Write their fifthD=5/14, sixthF, seventhZ. Their actual22 depth6 equation with target23 sixth10 gives F=5/14.
The actual depth7 equation with target23 seventh4 forces F=14,Z=9,H22(7)=0.
For all three original profiles, the full actual22 low carry at7 equals1.
Accepted StationaryNineTail.stationary_nine_tail_impossible at actual22→23, d=7 uses original source coefficient9, L22(7)=1,H22(7)=0 and targetH23(7)=0. It excludes this one branch.

## Remaining proposed public profiles

All have actual23.take5=[16,11,8,10,9],H23(5)=1 and actual24.take5=[14,3,18,1,0].
1. Actual23.take7=[16,11,8,10,9,10,9],H23(6)=0,H23(7)=0; actual24.take7=[14,3,18,1,0,1,9]. Pair T10 with H24(7)=0, or T11 with H24(7)=1.
2. Actual23.take7=[16,11,8,10,9,10,8],H23(6)=0,H23(7)=1; actual24.take7=[14,3,18,1,0,1,18],T10. H24(7) stays unspecified.
3. Actual23.take7=[16,11,8,10,9,14,18],H23(6)=1,H23(7)=1; actual24.take7=[14,3,18,1,0,10,18],T10. H24(7) stays unspecified.

No unique surviving history or whole-A1 exclusion is claimed. Original row identities and all omitted-suffix carries must remain separate in the forthcoming actual-row adapter. Do not infer H20(4) from H20(3)=0; no such inference is used above.
