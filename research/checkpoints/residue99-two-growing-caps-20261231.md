# Residue-99: exact two-cap stock balance and cancellation gates

Status: **paper proof, not Lean-kernel-checked; decimal existence OPEN.** Independent analytic checkpoint, 2026-12-31 Pacific. Original operation throughout. No positive all-time seed is claimed. Both supplied source SHAs (48eb1eecdb40d7802e4f1173b97a52440200a0d5 and 1fe5d48541452d0b574f62a06ac7bebe62314ab9) returned GitHub 422 and issue 962 returned 404 in this session; no claim about their contents or novelty relative to them. Serotine registration returned AGENT_LIMIT. Repository README at main explicitly states OPEN. No Lean executable available locally.

## 1. Setup: arbitrary simultaneous cap lengths

All digits indexed low-first. Let n>0 have true width L, digits a_i, leading digit a_{L-1}>0. Let w be a length-p periodic digit reference, extended to all indices, with p>=1. Define e_i=a_i-w_i and the reflection depth d(i)=min(i+1,L-i). Put
```
D = max({d(i): e_i != 0} union {0})
R_i = e_i + e_{L-1-i}
H = max({d(i): R_i != 0} union {0})
C = D-H >= 0
S = L-2D.
```
D is the maximum of the two actual cap depths, not a fixed cap bound. H measures the support of the reflected **sum** of the two defects. C is actual antisymmetric cancellation: at every depth >H, e_i=-e_{L-1-i}. In particular C>0 requires both caps to attain depth D. No symmetry of the original digits or of the caps is assumed.

The actual raw columns are q_i=a_i+a_{L-1-i}. Set Q_i=w_i+w_{L-1-i} (p-periodic, true width phase). Thus q_i=Q_i+R_i. Assume Q is not identically 9 and L-2H>=2p+1. This hypothesis concerns the literal central raw stock, not padding. The periodic carry c*_i in {0,1} is uniquely determined by c*_{i+1}=floor((Q_i+c*_i)/10): a non-9 column resets the carry independent of incoming bit, so scanning one full period determines a unique periodic solution. Set v_i=(Q_i+c*_i) mod 10. Actual carries c_0=0, c_{i+1}=floor((q_i+c_i)/10), actual old-width digits y_i=(q_i+c_i) mod 10, g=c_L in {0,1}; the true new width is L+g, with a new leading 1 exactly when g=1. Since n>0 and n+rev(n)>=n, there is no width shrink. Extend v periodically including that new digit position.

Write delta_i=c_i-c*_i. The exact signed defect recurrence is
```
y_i-v_i = R_i + delta_i - 10 delta_{i+1}.
```
In the central raw band H<=i<L-H, R_i=0. Let m be the least nonnegative integer with Q_{H+m}!=9 (m<p). Define P=0 if delta_H=0, and P=m+1 otherwise. The discrepant carry survives each Q=9 column and is reset at the first Q!=9 column; each of those P output digits differs from v. After that reset, actual and reference carry agree all the way to the high-side raw boundary j=L-H.

## 2. Exact stock identity, including physical growth

Let K be the depth of the output defects relative to the OLD width L, and D' the depth relative to true width L+g, both against v.

**Theorem.** Under the above hypotheses:
- K=H+P.
- If H>0 and P=0, D'=H+g.
- If P>0, D'=H+P.
- If H=P=0, D'=1 exactly when g=1 and v_L!=1; otherwise D'=0.

Proof: if P>0, the last affected central column is H+P-1, strictly on the low half because L-2H>=2p+1. It is the unique deepest affected column; the high raw boundary and any high defects are at old depth at most H. The new leading digit and the one-place shift of the high defects cannot exceed H+P. Thus K=D'=H+P.

For P=0, all central digits match v. If H>0, the deepest raw pair is i=H-1, j=L-H, with R_i=R_j!=0, and delta_{i+1}=delta_j=0. Equality of actual and reference carry exits at i rules out |R_i|>=10: if q_i>=Q_i+10 then q_i>=10,Q_i<=8, hence exits are 1 and 0 irrespective of inlet; the negative case reverses them. Therefore 1<=|R_j|<=9. At j, y_j-v_j=R_j-10 delta_{j+1} cannot vanish. This gives a high-side defect at exactly depth H, proving K=H, and it shifts to depth H+g in true width. If H=P=0 all old-width digits match and only the new leading position can differ. This proves the theorem, including the central parity and leading digit, without treating any zero padding as a true digit.

Consequently let X=D'-(H+P), so X=g for H>0,P=0; X=0 for P>0; X=g*[v_L!=1] for H=P=0. Then
```
S' - S = g + 2 C - 2 P - 2 X.
```
Equivalently write E=1 for g=1,H=P=0,v_L=1 and E=0 otherwise, and J=P if g=0, J=max(P-1,0) if g=1. The exact simultaneous two-cap balance is
```
S' - S = 2 C - g + 2 E - 2 J.
```
There is no exceptional high-boundary carry-only growth when H>0. This point is crucial: allowing |R_j|=10 with P=0 gives a spurious stock source.

For any contiguous T-clock episode satisfying the raw-stock hypothesis with references propagated by the cyclic rule, let G_T=sum g, C_T=sum C, E_T=sum E, J_T=sum J. Then
```
S_T = S_0 - G_T + 2 C_T + 2 E_T - 2 J_T.
```
If physical central stock S_T>=s_min is retained, necessarily
```
2 C_T + 2 E_T >= G_T + 2 J_T + s_min - S_0.
```
Every actual infinite positive orbit has unbounded width: each step adds at least 1. Hence if the two caps tend to infinity (in particular D_t -> infinity), H=0 can occur only finitely often, since H=0 implies D'<=max(p,1). In this case E_T is eventually constant, and at least half of the total width gain must be paid by cumulative genuine antisymmetric cancellation, with additional payment for excess penetration J_T. In particular a cofinal regime with bounded total C_T cannot retain nonnegative central stock. This is a global obstruction to uncancelled two-cap growth; it is not a bound on arbitrary decimal orbits or all periodic-core trajectories.

## 3. Exact next-clock cancellation gates

Assume H>0 and use the same propagated v. Define C' using the actual new width and the reflected defects against v. Then C'>0 iff the deepest new pair cancels. The following cases exhaust the possibilities (the depth is far from the true center under the stock hypothesis).

- If g=1,P=0: deepest high defect at H+1, low cap at most H, hence C'=0.
- If P>g: deepest low defect at H+P, high cap at most H+g, hence C'=0.
- If g=0,P=0: use i=H-1,j=L-H and z=R_i=R_j. The pair of deepest output defects is z+delta_i and z-10 delta_{j+1}; their sum vanishes iff 2z+delta_i-10 delta_{j+1}=0. Because delta bits lie in {-1,0,1} and z!=0, this is equivalent to z=5 or -5, delta_i=0, delta_{j+1}=z/5. This is an exact iff, not a sufficient approximate carry rule.
- If g=1,P=1: deepest new low position is H, paired with old high position j=L-H. Their defects are delta_H and z-10 delta_{j+1}, respectively. The cancellation condition is z=10 delta_{j+1}-delta_H. A nonzero raw defect producing delta_H!=0 must have the same sign as delta_H (opposite sign would make the actual total no larger/no smaller than the reference total). Hence this is equivalent to z=9 delta_H and delta_{j+1}=delta_H. Again an exact iff.

These gates reduce replenishment to signed ±5 F contacts or signed ±9 G contacts with the specified carry agreement. A C'>0 event may peel many layers; the gates are for the deepest pair and do NOT assert the amount of peeling. Unbounded C requires arbitrarily long exactly opposite defect annuli, rather than two independent growing polynomial degrees.

## 4. Exact residue 99 and a constructive pivot

For true width L, since 10^2=1 mod 99,
rev(n) = 10^(L-1)*n mod 99, including when trailing zeros shorten rev(n). Thus n=0 mod99 implies n'=0 mod99 at every true width and growth clock. For the finite reference W_L=sum_i w_i 10^i and signed defect E_n=sum_i e_i10^i, the exact required seed condition is E_n=-W_L mod99. If p is even and L=mp+s, W_L= m*W_p+sum_{i<s}w_i10^i mod99. This imposes congruence on the actual root, not on independently chosen caps. For a reflected antisymmetric pair at depth i+1, its contribution is e_i*(10^i-10^(L-1-i)), zero at odd L and a multiple of 9 at even L. Therefore deep cancellation annuli cannot independently change the mod-9 charge; at odd width they cannot change the mod-99 charge at all.

For p=2 a nonconstant core retained at all clocks is impossible under the stock hypothesis: eventually a true width is even, at which point Q_i=w_0+w_1 is constant. Its periodic carry normalization is uniform, including the all-9 case (constant carry 0 or 1). Any sufficiently long surviving matched central band becomes uniform, so it cannot simultaneously match a different primitive period-2 reference. This rules out the period-two bulk, not period four.

A distinct viable target is a **bulk asymmetry witness** independent of cap digits. If a periodic reference w is asymmetric under i -> (L-1-i) mod p, and a symmetric central matched band contains p consecutive positions, then the actual n is nonpalindromic: the reflected witness occurs in the physical matched band. Thus an infinite sequence of such references plus a closed two-cap stock/carry law would suffice without an exterior palindrome classifier.

Here is an explicit period-four reference cycle (low-first strings); r=(L-1) mod4 and clock F=0/G=1. This is directly checked from four columns per row. It is not an actual finite-orbit certificate; the listed clocks must be enforced by real cap carries.
```
w     r clock Q             c* low-first
4653  0 F     8,9,10,9      1001
9900  0 G     18,9,0,9      0110
8019  1 F     8,8,10,10     1001
9801  1 G     17,17,1,1     0110
7821  2 F     9,16,9,2      0011
9603  2 G     9,12,9,6      0011
9207  3 F     16,2,2,16     1100
7326  3 G     13,5,5,13     1100
```
Each row normalizes to the next w, and r advances by g; all eight are primitive period four and reflection-asymmetric. Four growth events per return impose at least two total cancellation layers per cycle in the long run, plus excess penetration. Scalar gates imply no cancellation at the next clock from 9900/G, 8019/F, 9603/G or 9207/F; direct substitution into the conditions in section 3 gives this. The remaining four phases are the only possible replenishment phases for H>0 on this cycle. This narrows the constructive task to repeated simultaneous opposite-defect annuli with actual ±5/±9 entry gates; no fixed cap enlargement is proposed.

## 5. Differential diagnostic (not a proof or a finite-timer existence claim)

Python 3, deterministic seed 196, 120000 trials, p=1..8, arbitrary true widths, independently perturbed caps including antisymmetric pairs. 106349 trials satisfied the hypotheses, 1202 of them actual residue-99 seeds; 269292 antisymmetric pair perturbations constructed before filtering. All passed the exact K,D',stock,original integer addition and mod99 checks and the necessary next-clock cancellation gates. Reproduction:
```python
from random import Random
def depth(e):
    L=len(e)
    return max((min(i+1,L-i) for i,x in enumerate(e) if x), default=0)
def add_raw(q,c0=0):
    c=[c0];y=[]
    for z in q:
        y.append((z+c[-1])%10);c.append((z+c[-1])//10)
    return y,c
def check(n,w):
    L=len(n);p=len(w);r=(L-1)%p
    q0=[w[i]+w[(r-i)%p] for i in range(p)]
    if all(x==9 for x in q0):return False
    v0,cstar=next((v,c) for c0 in (0,1) for v,c in [add_raw(q0,c0)] if c[-1]==c0)
    q=[n[i]+n[L-1-i] for i in range(L)]
    e=[n[i]-w[i%p] for i in range(L)]
    R=[e[i]+e[L-1-i] for i in range(L)]
    D=depth(e);H=depth(R)
    if L-2*H<2*p+1:return False
    y,c=add_raw(q);g=c[-1];yn=y+([1] if g else [])
    m=next(j for j in range(p) if q0[(H+j)%p]!=9)
    P=0 if c[H]==cstar[H%p] else m+1
    K=depth([y[i]-v0[i%p] for i in range(L)])
    assert K==H+P
    if P:shift=0
    elif H:
        assert abs(R[L-H])!=10
        shift=g
    else:shift=int(g and v0[L%p]!=1)
    Knew=depth([yn[i]-v0[i%p] for i in range(L+g)])
    assert Knew==K+shift
    assert L+g-2*Knew == L-2*D+g+2*(D-H)-2*P-2*shift
    if H:
        en=[yn[i]-v0[i%p] for i in range(L+g)]
        Hnext=depth([en[i]+en[-1-i] for i in range(L+g)])
        Cnext=Knew-Hnext
        if (g and P==0) or P>g:
            assert Cnext==0
        elif g==0 and P==0:
            if Cnext:
                i=H-1;j=L-H;z=R[i]
                assert abs(z)==5 and c[i]==cstar[i%p]
                assert c[j+1]-cstar[(j+1)%p]==z//5
        elif g==1 and P==1:
            if Cnext:
                i=H-1;j=L-H
                assert R[i]==9*(c[H]-cstar[H%p])
    N=sum(x*10**i for i,x in enumerate(n));Y=sum(x*10**i for i,x in enumerate(yn))
    assert Y==N+int(str(N)[::-1]);assert Y%99==(N+pow(10,L-1,99)*N)%99
    return True
rng=Random(196);ok=0;mod99=0;cancel=0
for trial in range(120000):
    p=rng.randrange(1,9);k=rng.randrange(0,16);L=2*k+2*p+1+rng.randrange(15)
    w=[rng.randrange(10) for _ in range(p)]
    n=[w[i%p] for i in range(L)]
    for i in range(k):
        if rng.random()<0.3:
            d=rng.randrange(-min(n[i],9-n[L-1-i]),min(9-n[i],n[L-1-i])+1)
            n[i]+=d;n[L-1-i]-=d;cancel+=1
        else:
            n[i]=rng.randrange(10);n[L-1-i]=rng.randrange(10)
    if n[-1]==0:continue
    if check(n,w):
        ok+=1
        if (sum(n[::2])+10*sum(n[1::2]))%99==0:mod99+=1
print(ok,mod99,cancel)
```

## Open obligation

Construct actual finite caps with an autonomous genuine carry calendar, a nondepleting cumulative cancellation law, a true periodic center of adequate length and the exact mod99 root condition; or derive a different complete existence proof. This checkpoint proves the stock accounting and cancellation gates, not their recurrence on an actual safe orbit. No Lean kernel check or existence claim. No changed operation or conjecture.
