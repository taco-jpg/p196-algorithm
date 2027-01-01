# P53/W51: exact isolated-center defect transport and corrected variable-time contact timer

Status: PAPER PROOF with independent exact Python carry and literal integer controls; NOT Lean-kernel-verified in this environment. No all-time renewal or Lychrel existence claim. Original definitions unchanged.

## 1. True-center defect recurrence (both parities)

Write the full units-first symmetric raw pair-sum vector q of actual length L. A centered nonempty symmetric support D of width s has q=18-D on that interval, with D_j in 0..18 and D_0=D_(s-1)>0. If s is odd require the middle D even. Assume a homogeneous 18 guard on each side separating this support from the exterior. For a zero stock the corresponding convention is q=D instead. Let a be the low-side support start, b=L-1-a its reflected endpoint, and g the ACTUAL growth bit (not a chosen center clock).

In the 18 case, the carry complement f=1-c and digit complement e=9-d satisfy
    e_i = D_i + f_i - 10*f_(i+1).
The incoming f at the support is zero, because a preceding 18 resets actual carry to 1. In the zero case the same formula holds for actual carries/digits. Normalize D from low to high, yielding s digits e_0,...,e_(s-1) and outgoing bit h. Include one extra digit e_s=h in the guard; everything else outside the local support is zero. This is ordinary decimal normalization, not a circular or virtual-center rule.

The new reflected defect is e_i+e_(L+g-1-i), in global coordinates. In support-local coordinates:
* G: reflect the length s+1 word (e_0,...,e_(s-1),h); support starts at a, width s+1.
* F with h=0: reflect the length s word e; support starts at a, width s.
* F with h=1: reflect the length s+2 word (0,e_0,...,e_(s-1),1); support starts at a-1, width s+2.

Here "reflect" means add the word pointwise to its reversal. These are exact minimal symmetric supports, not upper bounds: if h=0, D_0=D_(s-1)>0 implies D_0<=9, and e_0>0. If h=1 the extra digit is 1, so the extreme is nonzero. On G, e_0+h>0 in either case. On every clock the true center/parity is the actual reflected axis; no free terminal bit is selected.

Let E_t count flat steps with h=1 and G_t count actual growth. Then EXACTLY
    a_t = a_0 - E_t,
    s_t = s_0 + G_t + 2 E_t.
The first nonextreme column NEVER retreats inward while the guard separates the exterior and center. In particular a nonzero central collar cannot remain bounded in physical width during unbounded growth. It cannot disappear in isolation, even if neutral modulo 9. A reset must make genuine contact, change its location/species, or use a different stock.

## 2. Neutrality and the c4 correction

The full defect mass H=sum(D)/2 is integral (the raw middle is even). Including the outgoing bit, the normalized digits have sum congruent to sum(D) mod 9. Reflecting doubles this sum, so H' = 2H mod 9 in all three cases. For the given actual P53/W51 phase0 literals, sum(P)=1 mod 9 and sum(W)=8 mod 9; all 9/18 stocks are neutral. Thus the positive integer represented by this family satisfies N=-H mod 9.

The c4 singleton has D=(14), H=7 and N=2 mod 9. No number in this orbit can equal ANY pure-centered18 P53/W51 phase0 target with unchanged P,W and no additional nonneutral collar (that target is 0 mod9), regardless of reset time, stock lengths, or prefix charge at release. This is a GLOBAL charge obstruction, not merely the previously reported fixed-cut prefix charge obstruction. A neutral center4 modification is D=(2,14,2), i.e. true full raw center (16,4,16): H=9. It removes the global mod9 obstruction but does NOT eliminate the support-growth law. More generally a new bounded collar at phase0 must carry the residual H, or an altered exterior must carry it.

## 3. Exact all-k variable-time separated timer

For P,W from research/checkpoints/variable-time-reset-center/scan.cpp (the constants below), start with outer half
    H0=P 9^(8+m) W 18^n
and full row H0 ++ (18-D) ++ reverse(H0).
Let B_t be the first position of the homogeneous 18 tail in the reference exterior with no central defect. The original 24-clock phase0 exterior has actual calendar (GFFF)^6 and returns with m+6; hence B_(24j)=B_0+6j. This can also be verified entirely on the semi-infinite exterior, without virtualizing the actual center: one 18 beyond the last non18 resets both carries, the exact finite prefix update is in the source below, and the fixed cut 56 lies in an Opp9 run throughout all 24 phases. Inserting any m>=0 extra nines there commutes with every F/G step: low/high digits inserted are constant complementary digits; the G delay at the insertion cut agrees with its preceding high digit. Thus one finite exact 24-phase calculation plus the insertion identity proves all m. The first five raw coefficients contain an odd entry on all phases, hence every actual row with this exterior is nonpalindromic.

Each clock B_(t+1)<=B_t+1, since the old 18 half-tail starting at B_t has low digits 9 after its first column and high digits 9 throughout, and F/G only combines same/adjacent outside indices. This bound includes the G delay. For a real centered defect at a_t, at least three 18 columns between B_t and a_t suffice to make both updates independent: actual low carry entering the central region and actual high carry entering the exterior are reset by the 18 guard; the G pairing accesses at most one adjacent old column. In particular the actual terminal high carry is precisely the exterior g.

Fix a symmetric valid nonzero D, m>=0, k>=0, and n0>=20. Independently iterate the exact defect recurrence for T=24k with calendar (GFFF)^(6k), recording E_T and D_T. Choose the INITIAL 18 stock
    n = n0 + 6k + E_T.
At t=24j+r<T the gap is bounded below by
    a_t-B_t >= n0 + 6(k-j) - r + E_T-E_t >= n0-17 >= 3.
This is an induction using the separated update; it never assumes a future carry after separation fails. At T, G_T=6k and B_T=B_0+6k, so the gap is EXACTLY n0. The actual 24k steps are all safe and the endpoint is exactly
    H1 ++ (18-D_T) ++ reverse(H1),
    H1 = P 9^(8+m+6k) W 18^n0,
    |D_T| = |D|+6k+2E_T.
All start rows are realizable positive finite integers: assign high digit min(9,q), low digit max(0,q-9) to each pair and take the true middle q/2 when odd. P has odd entries, hence this realization is nonpalindromic. The ordinary integer recurrence is exactly normalization of the raw symmetric coefficients followed by refolding.

Contrast the singleton c18 (no defect) protected macro n->n-3. A nonzero isolated cap costs at least 6k of actual separation stock over k macros, not 3k; flat overflows cost E_T further. Starting with n0+3k cannot protect k full laps for arbitrarily large k. The corrected all-k timer produces a deterministic growing true-center collar at contact, not a bounded collar.

This is not a nondepleting return. The remaining obligation is a genuine contact that converts the enlarged outer Opp9 stock and D_T into a suitable new phase0 family, with enough reserve to repeat. D_T grows, and the neutral c4 modification does not prove such a collision. No numerical scout or extrapolation is used for the all-k separation theorem.

## Reproduction (Python 3)

Run this source. The 24-clock exterior certificate is a finite exact calculation; the sample full-row/literal integer controls only cross-check the analytical induction, not establish its universal quantifiers. No Lean executable/lake in this session; no official kernel replay, and Serotine registration returned AGENT_LIMIT.

```python
P=(10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9)
W=(6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8)
assert (sum(P)%9,sum(W)%9)==(1,8)
def norm(q,c=0):
    d=[]
    for v in q:
        c,r=divmod(v+c,10);d.append(r)
    return tuple(d),c
def reflect(e): return tuple(a+b for a,b in zip(e,e[::-1]))
def step(q):
    d,g=norm(q)
    if g:d+=(g,)
    return reflect(d),g,d!=d[::-1]
def exterior_step(p):
    q=p+(18,)
    A,_=norm(q)
    B,g=norm(q[::-1],1);B=B[::-1]
    assert q[55:57]==(9,9)
    assert A[55]==A[56] and B[55]==B[56] and A[55]+B[55]==9
    y=tuple(a+b for a,b in zip(A,(1,)+B[:-1] if g else B))
    assert y[56]==9
    while y[-1]==18:y=y[:-1]
    return y,g
p=P+(9,)*8+W
for t in range(24):
    assert any(v%2 for v in p[:5])
    p,g=exterior_step(p);assert g==int(t%4==0)
assert p==P+(9,)*14+W
def defect_step(D,g):
    assert D==D[::-1] and D[0]>0
    e,h=norm(D);s=int(not g and h)
    if g:e+=(h,)
    elif h:e=(0,)+e+(h,)
    z=reflect(e)
    assert z[0]>0 and len(z)==len(D)+g+2*s
    assert (sum(z)//2-sum(D))%9==0
    return z,s
def timer(k,D,n0=20,m=0,literal=False):
    T=24*k;tail=D;E=0
    for t in range(T):
        tail,s=defect_step(tail,int(t%4==0));E+=s
    H=P+(9,)*(8+m)+W+(18,)*(n0+6*k+E)
    q=H+tuple(18-v for v in D)+H[::-1]
    ref=H+(18,)*len(D)+H[::-1]
    if literal:
        h=len(q)//2
        st=''.join(str(min(9,v)) for v in q[:h])
        if len(q)%2:st+=str(q[h]//2)
        st+=''.join(str(max(0,v-9)) for v in q[:h][::-1])
        x=int(st)
        assert reflect(tuple(map(int,str(x))))==q
    a=len(H);d=D
    for t in range(T):
        q,g,safe=step(q);ref,rg,rsafe=step(ref)
        assert g==rg==int(t%4==0) and safe and rsafe
        d,s=defect_step(d,g);a-=s
        assert q==ref[:a]+tuple(18-v for v in d)+ref[a+len(d):]
        b=max(i for i in range(len(ref)//2) if ref[i]!=18)+1
        assert a-b>=3
        if literal:
            x+=int(str(x)[::-1]);st=str(x)
            assert reflect(tuple(map(int,st)))==q and st!=st[::-1]
    H=P+(9,)*(8+m+6*k)+W+(18,)*n0
    assert q==H+tuple(18-v for v in tail)+H[::-1]
    return E,len(tail)
import sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
for D in ((14,),(2,14,2),(6,12,6),(1,1)):
    for k in (0,1,2,3,4,8,16,32):
        z=timer(k,D,literal=k in (1,2,4))
        if k in (1,4,16,32): print(D,k,z)
print('PASS')
```

Observed c4 singleton (k,E,width)=(1,4,15),(4,12,49),(16,53,203),(32,103,399). Neutral center4 cap (2,14,2): (1,3,15),(4,14,55),(16,52,203),(32,101,397). These counts are controls, not periodicity claims.
