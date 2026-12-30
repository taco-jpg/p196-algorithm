# Original A1 sixth10 obstruction candidate

Status: checked symbolic source-work argument; full Lean continuation is not yet authored. The earlier three-profile source ade1c7e574fdab7ec23d2370927ccb41fdfab30c remains unchanged 和 independently review-pending. No compiler, solver, census or native result is claimed.

Original premises: capsB width rows, independent b=0/80/160, actual31.take5=[8,10,10,9,13], actual27.take5=[14,13,6,4,6], actual25.take5=[8,12,10,1,1].

Exact b7dd A-first-sixth supplies H25(6)=0 和 either T25six10 with26six0,27six3/H27(6)=0,28six6,29fifth9, or T25six11 with26six2,27six5/H27(6)=0,28six10,29fifth4.

The new earlier three-profile source ade1 supplies actual23 seventh9/8/18. Its width>=7 plus actual scalar23=4/16/10 excludes width7, giving width>=8 internally.

## T25six10 with actual24 seventh9

The paired earlier history has23.take7=[16,11,8,10,9,10,9],H23(7)=0 和24.take7=[14,3,18,1,0,1,9],H24(7)=0.
Write X=23eighth,c=H23(8),U=24eighth,d=H24(8),W=25seventh,e=H25(7).
Original23 gives (X+1)%10+(X+c)%10=U with (X+c)/10=0. This gives U>=1, retaining X9/c0→U9.
Original24 moving depth8 gives U%10+(9+(U+d)/10)%10=W, with (U+d)/10=H24(7)=0. Thus W=U+9.
Actual H25(6)=0 gives (W+e)/10=0, hence W<=9, forcing U=0. Contradiction.

## T25six10 with actual24 seventh18

Both remaining earlier profiles have24.take7=[14,3,18,1,0,S,18],S1/10. Their actual low carry before the eighth is1. Original24 moving depth8 gives
(U+1)%10+(18+(U+d)/10)%10=W.
Original U<=18,d<=1 means the high addend is8 or9; hence W>=8. Actual H25(6)=0 gives W<=9, retaining W8/9.

The actual25 depth6 edge with H25(6)=0 fixes26.take6=[17,5,1,3,3,0]. Its depth7 equation is
(W+1)%10+(W+H25(7))%10=V26seven.
The same H25(6)=0 retains (W,H25(7),V)=(8,0,17),(8,1,18),(9,0,9).

The original26 depth7 equation is
V%10+(0+(V+H26(7))/10)%10=Z27seven.
Keep the literal zero high addend in Lean until explicit Nat.zero_add normalization. V17/18 gives Z8/9; V9 gives Z9 or10. Actual H27(6)=0 excludes Z10, so Z8/9. No value of H26(6) is chosen.

The actual27 prefix6 is[14,13,6,4,6,3]. Its low carry before seventh is0. Its SAME depth7 equation gives28seventh G=Z%10+(Z+H27(7))%10. Actual H27(6)=0 retains G16/17/18.

The actual27 depth6 edge with H27(6)=0 also fixes28.take6=[9,7,13,8,12,6]. Its low carry before seventh is0. The original moving28 depth7 equation gives29sixth Y=G%10+(6+(G+H28(7))/10)%10. Original G16/17/18 和 H28(7)<=1 force the quotient1, hence Y>=13.

Exact corrected Terminal31TenNineThirteenEarlier source b7111181db14a5755c60e72d080e1de57b97379a supplies actual H29(5)=0 under h31. The original recurrence H29(5)=(Y+H29(6))/10 then forces Y<10. Contradiction.

## Intended unique A1 consequence

Both T25six10 cases are impossible. The existing b7dd disjunction leaves T25six11,26six2,27six5/H27(6)=0,28six10,29fifth4. The ade1 earlier disjunction then leaves only23.take7=[16,11,8,10,9,10,9] withH23(5)=1,H23(6)=H23(7)=0, 和24.take7=[14,3,18,1,0,1,9] withH24(7)=1. H26(6) stays unspecified. This is a proposed necessary unique history, not a whole-A1 exclusion. Full physical adapters must be authored before claiming a completed source result.
