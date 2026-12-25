# A1 original21 eighth9 crossing obstruction

Status: symbolic argument checked; full Lean actual adapter is being written. No native, solver, census, archive or ref action.

Exact predecessor packet: source ed63d6d0226b3e37896784e1058628f0126247bd / manifest3c4c244d07a822a969fc6809eb35290a8472aef7. The source remains independently review-pending and native-pending. Unique-prior source85c545af7b1678f262d10cb6a9a10cd48ecca628 / finala4e2c5e837cb63f78417e09dc5a3dc8f94571b0d is independently source-reviewed.

Scope: unchanged original caps, b=0/80/160, Q31.take5=[8,10,10,9,13], Q27.take5=[14,13,6,4,6], Q25.take5=[8,12,10,1,1]. Every Qs and Hs(k) is the same actual original row and omitted-suffix high carry.

Assume actual Q21[7]=9. The source-complete predecessor formulas give width>=9 and force the specific earlier crossing:
H21(8)=1, Q22[7]=9, H22(8)=1, Q23[7]=4.
The corresponding forward tuple gives H23(8)=1.
The unique-prior theorem supplies Q21.take7=[9,5,13,6,7,7,6] and Q22.take7=[18,11,6,13,14,14,13].

Put n=Q21[8], a=H21(9), y=Q22[8], d=H22(9), x=Q23[8], c=H23(9). Actual source21 depth9 gives
n%10+(n+a)%10=y,
with (n+a)/10=H21(8)=1, n<=18 and a<=1.
The genuine n9/a1 crossing yields y9. Otherwise n>=10 and y=2n+a-20<=17. Thus y<=17.

Actual source22 depth9 has low incoming1 after its eighth9 and high header9:
(y+1)%10+(9+(y+d)/10)%10=x.
Its actual H22(8)=1 gives (y+d)/10=1, so x=(y+1)%10. The same actual bit bound d<=1 gives y>=9; together with y<=17 this yields x<=8.

Actual H23(8)=1 requires (x+c)/10=1. The source23 depth9 partial-edge bit bound gives c<=1, contradicting x<=8. Width9 is already supplied by the predecessor, so all depth9 projections and strict index8 recurrences are available without a new width premise.

The intended first public endpoint excludes Q21[7]=9 under the unchanged A1 premises. A thin second endpoint removes only this earlier crossing, retains the other five paired21/22/23 eighth tuples, and derives actual H22(7)=0 from Q22[7]<=4 and actual H22(8)<=1. No H26(6) selection or whole-A1 exclusion is claimed. No stationary-nine theorem is applied at odd21 or23.
