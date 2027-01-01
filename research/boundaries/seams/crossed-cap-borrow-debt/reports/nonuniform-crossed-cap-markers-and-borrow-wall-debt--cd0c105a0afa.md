# Simultaneous crossed-cap markers, borrow-wall charge, and positive-seam exhaustion (2027-01-01)

Status: independent paper derivation and exact-integer diagnostic, **not Lean-checked**, not an existence certificate. Original semantics: `lean/P196/Foundations/LychrelDigitSums.lean` (reverse10, step, orbit, IsLychrel). The repository toolchain is Lean 4.19.0. Local Lean executable absent; external DNS unavailable. No new axioms, no new branch/PR, no active Lean source modified. A full kernel proof and a genuine growing renewal remain open.

## 1. Exact nonuniform signed anchors

Write N=sum a_i 10^{e_i}, e_0=0, with ordered disjoint chunks of precision r_i, P_i=10^{r_i}, e_i+r_i <= e_{i+1}. Put b_0=0, t_i=a_i-b_i, b_{i+1}=[t_i<0], assuming -P_i <= t_i<P_i. Top b_{m+1}=0, true W=e_m+r_m (top t_m has r_m digits; r_m=0 allowed only for an empty top with true width verified). R_r denotes reversal of exactly r digits, including padding, R_0(0)=0. Then

rho_i=R_{r_i}(t_i+P_i b_{i+1})+b_{i+1}-P_i b_i,
reverse10(N)=sum rho_i 10^{W-e_i-r_i}.

Proof: put e_{m+1}=W, g_i=e_{i+1}-e_i. The actual normalized block is t_i+10^{g_i}b_{i+1}. For b_{i+1}=0 reversal pads with zeros; for b_{i+1}=1 it pads with nines, giving
R_{g_i}(block)=10^{g_i-r_i}(R_{r_i}(t_i+P_i b_{i+1})+b_{i+1})-b_{i+1}.
Multiply by 10^{W-e_{i+1}} and telescope the last boundary term into -P_i b_i at the reflected anchor. This is ordinary physical reversal at the true width, including all borrows. It does not require equally spaced anchors or equal precisions.

For a nonzero matched amplitude pair +a,-a (1<=a<P=10^r) with equal precision r and input flags b,c, let v=v10(a). The outgoing pair of rho coefficients has exact sum

D=(1-b-c) 11*10^{r-1-v}.

Proof: for b+c=1 the digit chunks are nine-complements and outgoing borrow flags sum to one, so rho's cancel. For b=c=0, use R_r(P-a)=P-1-R_r(a-1); sum is P+R_r(a)-R_r(a-1). For b=c=1 it is the negative of that. Incrementing a-1 changes its v trailing nines to zeros and increments the next digit; R_r(a)-R_r(a-1)=11*10^{r-1-v}-P. Thus simultaneous wall defects have valuation-dependent amplitude, not just a single scalar species. If equal opposite pairs are reflected onto one another, D is also the new pair-sum after the actual addition.

## 2. Global cap-to-interior debt; moving-anchor scope

Modulo 9, rho_i=a_i+2(b_{i+1}-b_i). For a contiguous interior (indices 1..m-1), let I be its total signed physical contribution modulo 9. Under the same separated cap/interior partition after addition (internal overlaps/recodings permitted, but no material transfer across the cap cuts),

I_next = 2 I + 2(b_m-b_1) (mod 9).

This telescopes exactly, independent of precision, valuation, number of marker species, or internal anchor motion. Finite decimal recodings preserve the residue because powers of ten are units equal to one modulo nine. For a pure anti interior I=0. Write d=b_m-b_1. A return to I=0 after T steps requires sum_{j=0}^{T-1} 2^{T-1-j} d_j=0 mod9. If at least one d_j is nonzero, T<=3 is impossible (largest signed binary weight exceeds sum of smaller weights; total absolute sum <=7). One isolated mismatch never repays. For an uninterrupted alternating mismatch d=+1,-1,... or its negative, first repayment is T=9: the weighted sum is (2^T-(-1)^T)/3 up to sign, divisible by 9 first at T=9. A pure return therefore cannot be forced by a lone cap absorption and subsequent zero-debt motions.

For nonzero pure mirror interior with signs s_i=[a_i<0], s_{m-i}=1-s_i, normalized wall charge summed over one representative of every pair is s_{m-1}-s_0 (telescoping s_{i+1}-s_{i-1}, using the virtual reflected end sign). In particular variable marker amplitudes do not remove the modulo-9 debt.

There is a useful sign lock in fixed ordered separated clusters: rho_i has sign of the *incoming* borrow (positive if b_i=0, negative if b_i=1) whenever a_i !=0, and rho_i=0 for a_i=0. Proof from 0<=R_r<=P-1 and outgoing sign; equality cases are exactly zero amplitude. In a cluster update i receives rho from m-i, so its correction has sign of preceding cluster m-i-1 if nonzero. If two nonzero clusters i and m-i-1 already share a sign, both retain it while no cross-cluster transfer occurs. In particular low cap and last interior cluster agreeing nonzero signs permanently lock, and the absolute low integer cap grows by >=1 at each step (true positive top has nonzero rho). Both-zero mirror species also remain zero. These are pruning statements for separated clusters, not global orbit restrictions.

## 3. Constructive exact crossed-cap feedback, including independent marker

New useful non-pure architecture:
N = x(1-10^B) + h(10^{A+B}-10^A) + u(10^C-10^D),
with integer x (signed or zero), positive h,u; 0<A<C<D<B<A+B, disjoint physical chunks with enough isolation. h,u can be finite decimal rationals relative to fixed reference anchors, or be recoded as integers by shifting both anchors of their species together. The fixed crossed distance is B; the independent central marker gap is D-C. For each species use matching padded precisions.

Order is x, -h, +u, -u, -x, +h. The incoming borrow bits of each opposite-amplitude pair are complementary:
* x and -x: 0 and 1 (the latter follows -u);
* -h and +h: [x<0] and [x>=0] (when x=0, the zero -x propagates the preceding negative borrow);
* +u and -u: 1 and 0.
Therefore every pair of rho coefficients cancels exactly, even at x=0. The h and -h reflections land B apart, as do the x and -x reflections. The central reflections land D-C apart. With M=A+B, r_h chosen from actual normalized top h-b_top, W=M+r_h, the exact update is
x_next=x+rho_h,
h_next=h+rho_x*10^{r_h-r_x},
u_next=u+rho_{-u}*10^{W-C-D-r_u}.
Positive h,u remain positive; decimal fractional updates correspond to common shifts of their two anchors. This is a genuine original arithmetic closure while chunks stay separated, not an abstract time-step or padded center. The last interior marker automatically drives the opposite low-cap correction: x>=0 implies rho_h<0; x<0 implies rho_h>0. Thus with low isolation (all other terms of N and reverse10(N) divisible by 10^g, |x|+|rho_h|<10^g), N cannot be a palindrome. The x=0 case is also safe.

Concrete family, for H sufficiently large:
N_H = 11*(10^{5H}-10^{H+2}) + 169400*(10^{2H}-10^{3H-6}).
Here x=0, A=H+2, B=4H-2, C=2H, D=3H-6, h=11, u=169400.
Exact symbolic root coefficients at e_i=iH are [0,-1100,169400,-847/5000,0,11]. Replays H=200,300,500: each 100 actual additions, 101 nonpal states, 42 genuine growth steps, widths respectively 1002..1044, 1502..1544, 2502..2544. Guard fails at state 12/19/38/72 for H=15/20/30/50 respectively (not palindrome claims). The formula gives arbitrary finite horizons by choosing H after the horizon, since finitely many finite decimal coefficient shifts and sizes must be accommodated. This is NOT a bounded-root argument or an infinite finite-seed proof.

Fixed B obstruction: while ordered separated closure holds, the h-copy chunk at A must end strictly below B (the -x position), so true W=A+B+r_h<2B (with effective shifts included). Therefore a fixed B, even with moving A,C,D and growing precision, cannot support all time: original N increases strictly at each clock. Genuine enlargement of B at a contact is necessary.

## 4. Stronger all-width obstruction: any single tracked positive central seam exhausts

This covers arbitrary coefficient growth, arbitrary trailing-zero jumps, and moving high anchor, not a bounded cap/period grid. Suppose n=10^e H+L, H,L>0, H not divisible by10, and ell=digits(L)<=e, h=digits(H). Put G=e-ell. Under true reversal, as long as lower and upper contributions continue to be disjoint,
L'=L+reverse10(H),
U'=10^e H+10^{e+h-ell} reverse10(L),
e'=v10(U'), H'=U'/10^{e'}.
Both terms are positive. The units digit of reverse10(L) is nonzero, and reverse10(H) has h digits.

If ell<h then e'=e and ell'>=h>ell: G decreases. If ell>h then e'=e+h-ell<e and ell'>=ell: G decreases. If ell=h, write k=v10(H+reverse10(L)). If k=0, e'=e and L increases by at least 10^{ell-1}. If k>0, the units of H and leading digit of L sum to 10; these are the leading raw sum for L+reverse10(H). Consequently ell'=ell+1. Meanwhile e'=e+k and h'=digits(H+reverse10(L))-k <= ell+1-k < ell'. At the next step, if the tracked cut still exists,
e''=e'+h'-ell'=e+digits(H+reverse10(L))-(ell+1)<=e,
so G''<=G-1. Every upward jump of the high anchor is repaid within one further actual clock. In the remaining equal-width k=0 regime, at most nine consecutive additions fit at the same lower width (each adds >=10^{ell-1}); a jump on the ninth clock can need one more clock to repay. Hence within <=10 actual steps the gap drops by at least one or the separated cut fails. A strict positive zero seam of length G>=1 cannot persist as the same tracked cut beyond 10G clocks; even allowing touching, no disjoint partition survives beyond 10(G+1) clocks.

This rules out keeping the crossed-cap construction's single positive middle seam indefinitely even by arbitrary high-anchor revaluation. It does NOT rule out an actual contact that splits/transfers stock and installs a different seam.

## 5. Contact pivot: exact algebraic re-split condition

Group the crossed construction across its positive central seam as N=10^B H+L (H a finite decimal rational, L an integer). Put K=h10^A, S=K-x, V=u10^C, Z=u10^{D-B}. Then H=S-Z and L=V-S, with 0<Z<1, V>0 and S integer. Large B leaves the two positive half chunks separate even after internal contacts. For a no-cross-cut-carry rebase to B+s, let Hs=H/10^s. A genuine strict single-central-positive-marker re-split necessarily has
S_s=ceil(Hs), Z_s=S_s-Hs, V_s=L+S_s.
Need 0<Z_s<1, V_s positive integer, and V_s/Z_s an exact positive power of ten. Then recover candidate K,x by integer rounding of S_s to a power-of-ten multiple, checking the physical low cap guard and strict disjoint positions. This is an exact necessary filter (not a sufficient all-time construction). For multiple signed central species, V_s and Z_s must instead split into matched signed decimal words with independent shifts; the ceil constraint survives whenever their total Z lies in (0,1). This is the proposed next genuine exchange problem.

Algebraic identity (Q-1)S-(R-1)V = (QR-1)S/R-(R-1)(V+S/R) is insufficient: if S=K-x, the inserted K/R overlaps the new -K/R cap and cancels. This is only a change of representation, not physical stock regeneration.

## 6. Independent diagnostic evidence

- 6,000 random literal checks of exact nonuniform signed anchor reversal; 44,424 exhaustive signed pair defect cases r=1..4, all pass.
- 5,000 exact variable decimal-offset steps versus literal original reversal, all pass; mod9 interior debt checked.
- Two independent single-digit dipoles, 46,656 sources with signed nonzero low and marker amplitudes 1..9, positive cap 2..9: 23,328 incur nonzero debt; no genuine nonzero pure anti return within eight clocks.
- 35,000 randomized nonuniform two-to-four marker sources (widths 1..6, independently shifted finite decimal amplitudes), horizon 30, exact rational separated model: 76,642 evaluated steps; 1,388 zero-debt contacts; 52 also nonincreasing low cap; no pure renewal. 34,161 cap-sign-lock prunes; 832 lost-species prunes; 7 reach horizon. Scoped diagnostics only.
- Follow-up contact search on 1,500 nonuniform crossed-cap/one-central-marker starts, 16 clocks each, 283,113 positive exponent-shift tests up to 14, no strict re-split; 19,427 states lacked a recognized original strict split. Not exhaustive all-width exclusion.
- The crossed family in section 3 is the constructive advance. Need non-pure stock transfer at actual seam contact, beyond these failed strict one-marker returns. No claim of Lean verification or existence.

## 7. Compact independent literal replay

```python
from fractions import Fraction as F

def p10(k):
    return F(10**k) if k>=0 else F(1,10**(-k))

def split(c):
    if not c: return 0,0
    v=0
    while c.denominator!=1: c*=10; v-=1
    u=int(c)
    while u%10==0: u//=10; v+=1
    return u,v

def rr(a,r):
    return int(str(a).zfill(r)[::-1]) if r else 0

def step(cs,H):
    us,vs,rs,bs=[],[],[],[0]
    for i,c in enumerate(cs):
        u,v=(int(c),0) if i==0 else split(c)
        t=u-bs[-1]; b=int(t<0)
        r=(len(str(t)) if t else 0) if i==len(cs)-1 else max(1,len(str(abs(t))))
        assert i<len(cs)-1 or t>=0
        us.append(u);vs.append(v);rs.append(r);bs.append(b)
    es=[i*H+v for i,v in enumerate(vs)]
    W=es[-1]+rs[-1]
    assert all(es[i]+rs[i]<=es[i+1] for i in range(len(es)-1))
    rho=[rr(u-bs[i]+10**r*bs[i+1],r)+bs[i+1]-10**r*bs[i]
         for i,(u,r) in enumerate(zip(us,rs))]
    n=sum(c*10**(i*H) for i,c in enumerate(cs))
    assert n.denominator==1 and len(str(int(n)))==W
    R=int(str(int(n))[::-1])
    assert sum(a*10**(W-e-r) for a,e,r in zip(rho,es,rs))==R
    assert n!=R
    out=list(cs)
    for i,(a,v,r) in enumerate(zip(rho,vs,rs)):
        out[-i-1]+=a*p10(W-(len(cs)-1)*H-v-r)
    assert sum(c*10**(i*H) for i,c in enumerate(out))==n+R
    assert out[1]==-100*out[-1] and out[-2]==-out[0]/100
    assert out[2]>0 and out[3]==-out[2]/1000000
    return tuple(out)

for H in (200,300,500):
    cs=(F(0),F(-1100),F(169400),F(-847,5000),F(0),F(11))
    for t in range(101):
        cs=step(cs,H) if t<100 else cs
    n=int(sum(c*10**(i*H) for i,c in enumerate(cs)))
    assert n!=int(str(n)[::-1])
    print(H, len(str(n)))
```

No current accepted DecimalLychrelExistence theorem was present in the retrieved README/current-state snapshot. This note must remain a research checkpoint until independently formalized and checked with Lean 4.19.
