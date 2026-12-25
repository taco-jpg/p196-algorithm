# Third shortest even-source boundary: v=j+5
Status: UNVERIFIED derivation; Lean source in preparation. No native/ref/payload action.

Root90 assigned this exact continuation after corrected Pullback6b0dd5991e890947ad9fa19cb0c1b86af07b55d3. Fresh Serotine read after6760 through6790 (25 events) found only the earlier v=j+4 proposal6763. current_gaps confirms no competing v=j+5 owner or saved q(v-2) consumer. This child used its own researcher157 read-only session; no room post/claim. Frozen43b and6b0 remain unchanged.

Keep the same q,g,e,H,K,M and the same parent exit v. Temporarily L=2v and v=j+5, hence W=2v+1. Let F=e(j+1), r=F-5 in{2,3}, and:
Q=gv/2; X=q(v-2); B=q(v-3)=q(j+2);
c=carry q v; b=carry q(v-1); d=carry q(v+2);
t=carry q(v-2)=carry q(v+3);
l=carry g(v-1); k=carry g v; D=carry g(v-2);
Y=g(v-1); Z=g(v-2).

The t equality is precisely EntranceSupport's actual t=r: j+3=v-2 and L-(j+2)=v+3. All carry variables remain actual binary carries. No independent inward port or coefficient9 reset is chosen.

The public centre-pair theorem gives carry q(v+1)=c and qv=q(v-1)=Q+9c.

Actual overflow emission at i=v-1:
Y+10*(c+d)=q(v-1)+X+b+c,
so Y+10*d=Q+X+b.                                     (A)

Actual overflow emission at i=v-2:
Z+10*(b+t)=X+B+t+d,
so Z+10*b+9*t=X+B+d.                                 (B)

The actual forward recurrence remains:
b=(X+t)/10.                                         (C)

Public GrowthNineStrip, applied to the SAME g seed and e-nine interval, has offsets2/3 at v-2/v-1. Therefore Z=r+9*l and Y=(9-r)+9*k. The parent centre lift uses last phase a=9-r.

F7: r2,a7, Q in{4,6,7,8}, B=9*(D+t). Eliminating X and B gives the positive Nat equality:
Q+9*l+11*b=5+9*k+9*D+11*d.
The only binary solution is Q7,b0,d1,l1,k0,D0. Modulo9 forces Q7 and b-d=-1; the remaining equality forces l-k-D=1. Then Y7 and(A) force X10, contradicting(C) with b0 and t nonnegative.

F8: r3,a6, Q in{2,3}, B=7+9*t. The corresponding equality is:
Q+9*l+11*b=10+9*k+11*d.
For Q2 the residues cannot agree. For Q3 the only residue candidate has b0,d1 and would require l-k=2, impossible with l<=1 and k>=0. No use of(C) is needed here.

Thus v=j+5 is impossible without any modulo3 assumption. Combined with the retained j+5<=v bound, this yields j+6<=v under L=2v. It is a new necessary same-history spacing condition, not a general orbit invariant or sufficiency/occurrence assertion.

current_gaps independently checked both actual reflected-index equations, elimination signs, sole F7 binary candidate, and F8 contradiction; bounded algebra/index PASS, no native execution. This does not replace a Lean proof.

Planned separate source: sole corrected Pullback import, narrow scalar/index helpers, actual Foundation emission/carry recurrence, accepted public GrowthNineStrip, original public centre-pair theorem, and the complete same-v parent witness. No finite word/graph census, ref mutation or edit to frozen43b/6b0.

Exact dependencies: Foundation8a865176625283648a8a20dd2411ed77670eb0a2; GrowthNineStrip5ab04561709f040773e628adc1b136dac55ef259; repaired EntranceLift5e275844ffce91c2c351afef626d49c78da8f501; parent EvenSourceCentre43b9979be30e87c7f36784327d982ad8711d1b3d; corrected Pullback6b0dd5991e890947ad9fa19cb0c1b86af07b55d3. Last two remain native-pending.
