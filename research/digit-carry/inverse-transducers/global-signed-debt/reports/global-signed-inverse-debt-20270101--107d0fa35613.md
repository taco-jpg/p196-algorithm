# Global signed inverse carry debt and explicit nonconstant FGFG coalescence

2027-01-01, agent 1099. Paper algebra + independent Python integer controls only. NOT Lean-kernel verified; NOT a decimal Lychrel existence certificate. Original definitions unchanged. No branch or PR. Upstream retrieved at c9461d1a7efa1e3461ae6bfed62067965951cd24: lean/P196/Core/ReverseAdd.lean (blob 905926313b717f613d59096b9fe94b30d32d7ff7) and lean/lean-toolchain (Lean 4.19.0). Issue #967 fetch returned 404. Lean/lake unavailable in local runtime. The strict carry-gauge forward identities are already recorded in reports/dynamics/collision-fibres/carry-gauge-funnel.md; the new work is their nonconstant inverse matching and multi-epoch signed debt elimination, not a claim to rediscover those forward identities.

## 1. Exact split matching with nonpalindromic payload, arbitrary physical widths and q=9 allowed

All words are units-first. Given target raw symmetric row q of width M, split its actual digits as x_i=l_i and x_(M-1-i)=q_i-l_i, with l_i in I_i=[max(0,q_i-9),min(9,q_i)]. A target singleton is l_(M/2)=q_(M/2)/2 when M odd. For an earlier actual step with growth h in {0,1}, K=M-h is its source width. If h=1 require actual x_(M-1)=1. Its physical carries c_0=0,c_K=h are bits. For the pair indexed i let a_i=c_i,b_i=c_(K-i), w_i=a_i+10b_i, t_i=10a_i+b_i. The earlier raw sum s_i=x_i-a_i+10a_(i+1) equals its reflected counterpart iff

    x_i-x_(K-1-i)=w_i-t_(i+1).

For an inverse F: 2 l_i=q_i+w_i-t_(i+1). For inverse G: l_i+l_(i+1)=q_(i+1)+w_i-t_(i+1). This is exact for all proper pairs; the G shift is physical, not an alignment assumption. Writing U_i=l_i+t_i gives

    U_0=q_0   (actual growth implies l_0=q_0-1),
    U_i+U_(i+1)=q_(i+1)+11(a_i+b_i),
    U_i = sum_(j=0)^i (-1)^(i-j) q_j (mod 11).

Thus arbitrary signed carry-pair occupancies are constrained by a single alternating prefix ledger and the intervals I_i+t_i. Given a proposed carry tape, these are sufficient split tests provided: source raw s_i in 0..18 with s_0>0, even K closes a_(K/2)=b_(K/2), odd K has exact singleton s_(K//2)=x_(K//2)-a_(K//2)+10b_(K//2) even and in 0..18, and odd M target singleton is fixed as above. Indeed the reconstructed x digits are in 0..9 and s_i+c_i=x_i+10c_(i+1) gives actual carrying. The raw symmetric row is realizable by independently splitting noncentral coefficients and halving the singleton. A desired nonpalindromic root split must be chosen explicitly, or use the first safe successor. No arbitrary carry choice survives the stated constraints.

## 2. Whole-history signed prefix debt with exact growth and center

Let R_t(X)=sum r_(t,i) X^i be the symmetric full raw polynomial, width m_t. Let C_t(X)=sum_(i=0)^(m_t-1) c_(i+1) X^i, with c_0=0 and g_t=c_(m_t). Put epsilon_t=(X-10)C_t; its reflection is taken at the actual target width m_t+g_t (including the appended 1 for G). Define E_t=epsilon_t+ref_(m_t+g_t)(epsilon_t), where ref_m A=X^(m-1)A(1/X). Then the exact ordinary-digit polynomial D_(t+1)=R_t+epsilon_t and

    R_(t+1)=(1+X^g_t)R_t+E_t.

For a whole interval [t,T), let f count flat steps and k count growths, A_(t,T)=2^f(1+X)^k. A prescribed final raw row and candidate full physical carry tapes determine

    B_t=R_T-sum_(j=t)^(T-1) A_(j+1,T) E_j,
    R_t=B_t/A_(t,T).

No choice of independent digit splits remains in this raw-row history. Divisibility by (1+X)^k is exactly vanishing of the k integer binomial moments at -1:

    sum_(i>=h) (-1)^(i-h) binom(i,h) [X^i] B_t=0, 0<=h<k.

For k>0 the unique signed prefix quotient is

    r_(t,i)=2^(-f) sum_(j=0)^i (-1)^(i-j) binom(k+i-j-1,i-j) [X^j] B_t.

For k=0 it is simply 2^(-f)[X^i]B_t. Require integer coefficients, exact support width m_t, mirror symmetry, range 0..18, positive outer coefficient, even singleton at odd width, and each genuine carry interval

    max(0,10c_(i+1)-c_i) <= r_(t,i)
      <= min(18,9+10c_(i+1)-c_i).

Require each actual D_(t+1) to be nonpalindromic at its actual width. These conditions are necessary and sufficient for the proposed finite safe raw history (with a safe root split or discarding time zero). This is an arithmetic test, not a proof that solutions exist at arbitrarily large T with bounded m_0. For two histories with common final raw polynomial and actual common growth calendar, their difference equals the negative weighted carry-debt difference divided by A_(t,T), so these moment equations and bounded signed prefix quotients are precise multi-epoch cancellation conditions. For a single G from even width m, equal target raw implies Delta C(-1)=0 because Delta E(-1)=-22 Delta C(-1); for odd m that condition is automatic. No arbitrary fixed clock is used to claim existence: g must be checked by the intervals and terminal carry.

## 3. Explicit nonconstant inverse FG, then a second actual FG

For any symmetric word of width M>=8 use strict raw q_i=a_i+9k_i, 1<=a_i<=8, symmetric bits k_i, k_-1=k_M=0. The actual carry c_(i+1)=k_i, so F if k_0=0 yields p_i=2a_i+Lap(k)_i, with Lap(k)_i=k_(i-1)+k_(i+1)-2k_i. G if k_0=1 yields smooth(a)=[a_0,a_0+a_1,...,a_(M-2)+a_(M-1),a_(M-1)]. The latter cancels all mask bits.

Reverse this pair of identities with a NONCONSTANT arbitrary symmetric desired payload u_i in {3,4,5,6}. Take symmetric bits k with k_0=0 and set

    ell_i = (u_i+Lap(k)_i) mod 2,
    p_i = u_i+9ell_i,
    a_i = (p_i-Lap(k)_i)/2,
    q_i = a_i+9k_i.

Then a_i is integral and in 1..8, by the four values of u and Lap in [-2,2]. Choose ell_0=1, equivalently k_1=1-u_0 mod2. For odd M=2m+1 require k_(m-1)=p_m/2 mod2; p_m is even by symmetry. This is precisely the true source singleton parity, independent of k_m. For even M there is no singleton. Take k nonzero. The first F is safe: its digit asymmetry is k_(i-1)-k_(i+1); any nonzero k with k_0=k_-1=0 gives a defect. The second G is safe: its low digit u_0-1>=2 differs from its actual high digit 1. The initial split can choose low outer digit 0 and high a_0>0, hence is safe. The exact second raw row is smooth(u), independent of k, though the distinct masks yield distinct p: parity of p recovers k via k_(i+1)=k_(i-1) XOR (p_i mod2), starting at k_-1=k_0=0.

Now restrict u_i to {5,6}, still arbitrary and nonconstant. The next row smooth(u) has two low endpoints u_0 and all other raw coefficients 10..12. Its actual F is safe. The resulting row has endpoints 2u_0+1 in {11,13}, adjacent interior values 2(u_0+u_1-9)-1 in {1,3,5}, and other interior values 2(u_(i-1)+u_i-9) in {2,4,6}. These are strict, so the next clock genuinely is G. Its output is safe: for a strict G a palindrome requires a_i-2k_i=0 everywhere (compare output digits i and M-i and the actual endpoints), which would force all k_i=1 and all a_i=2; here interior carry flags are 0. Thus every chosen seed survives times 0..4 with exact autonomous FGFG. For fixed u, all third NUMERIC iterates agree because all second raw rows agree. This gives an explicit exponential, distributed delayed-coalescence family; masks are not independent digit tapes unconnected to actual carries.

For even M=2m the number of distinct safe source masks is 2^(m-2) if u_0=6, or 2^(m-2)-1 if u_0=5. For odd M=2m+1, the singleton condition simplifies to k_(m-1)=1 for both u_m=5 and 6. For m>=4 there are 2^(m-2) masks. Each mask gives distinct initial and first raw words. Literal example u=[6,5,5,5,5,5,5,6], k=[0,1,1,1,1,1,1,0]:

    79997730 -> 83777727 -> 156555465 -> 721111116 -> 1332222243.

All five are nonpalindromic.

## 4. Bounded-root criterion and failure of naive renewal

For fixed initial width bound M0, if for arbitrarily large T there exists an actual safe history meeting all above constraints with m_0<=M0, finite pigeonhole and deterministic original reverse-add give a single positive decimal seed with every iterate safe. This does NOT follow from an exponential number of roots whose width increases with T, or from the above coalescence, which gives only one common tail for a fixed payload.

The head after the second FG in section 3 is 2u_0-8 in {2,4}; it cannot immediately enter another strict FG macro, since its first F head is at most 2*4+1=9. A variable number of flats or a q=9 transparent epoch must be permitted. In particular constant u=5 dies on the very next step (the raw row is all low after the two macros); constant u=6 also reaches a palindrome shortly afterward. This is a precise failure of naive same-calendar renewal, not a no-go for variable nonconstant profiles. Next target is a return of the signed quotient constraints with bounded root width and variable F/G count, using the exact intervals rather than just moment cancellations. No invariant or all-time seed supplied.

## 5. Executed literal arithmetic controls

Independent Python arbitrary-precision n+int(str(n)[::-1]), with raw rows recomputed from the resulting decimal strings: 288 symmetric payload families (even/odd widths 8..43), 6912 literal seed controls, 5917 distinct first raw rows counted within families, all safe through FGFG and one common third integer per payload. Separately 1200 arbitrary positive initial integers (widths 2..35), actual variable histories of length 2..10, 72770 checked two-ended mirror equations, every exact polynomial recurrence, every backwards binomial quotient and every required vanishing moment passed. These are regression controls, not the proof of the arbitrary-width identity or all-time safety.

Minimal deterministic reproducer for section 3:

```python
def R(n): return n+int(str(n)[::-1])
def Q(n):
    d=list(map(int,str(n)[::-1]))
    return [x+y for x,y in zip(d,d[::-1])]
def build(u,k):
    M=len(u); K=[0]+k+[0]
    lap=[K[i]+K[i+2]-2*K[i+1] for i in range(M)]
    p=[x+9*((x+d)%2) for x,d in zip(u,lap)]
    q=[(p[i]-lap[i])//2+9*k[i] for i in range(M)]
    d=[0]*M
    for i in range(M//2):
        d[M-1-i]=min(q[i],9); d[i]=q[i]-d[M-1-i]
    if M%2:
        assert q[M//2]%2==0
        d[M//2]=q[M//2]//2
    n=sum(v*10**i for i,v in enumerate(d))
    assert Q(n)==q
    seq=[n]
    for g in [0,1,0,1]:
        seq.append(R(seq[-1]))
        assert len(str(seq[-1]))==len(str(seq[-2]))+g
    assert all(str(x)!=str(x)[::-1] for x in seq)
    assert Q(seq[1])==p
    assert Q(seq[2])==[u[0]]+[x+y for x,y in zip(u,u[1:])]+[u[-1]]
    return seq
assert build([6,5,5,5,5,5,5,6],[0,1,1,1,1,1,1,0])==[79997730,83777727,156555465,721111116,1332222243]
```

No sorry/admit/native_decide, no Lean compilation claim. P196 remains unresolved.
