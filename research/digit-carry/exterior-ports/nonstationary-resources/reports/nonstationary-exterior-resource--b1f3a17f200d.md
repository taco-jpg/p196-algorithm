# Nonstationary exterior resource: finite dead-rank repair and zero-loss FG stock transfer
2026-12-31 Pacific. Analytic derivation with exact integer regressions; NOT a Lean acceptance or a decimal Lychrel existence proof.

## 1. Audit of the finite P12 projection

Source: commit ccd1aaea1b4faec45a5d3e4b8385bdcdca9198f2, lean/P196/MovingWall/{NineWireCore,P12WireNoGo}.lean. The P12 trie source blob e8c6777c3d102a18237e93d7ac9ff49b6c4080ea has 1881 dead leaves of ranks at most 17 and 2181 live leaves of potentials at most 193. The certificate checks live-to-live p+13 <= 96 dx+p', dead-to-dead strictly decreasing rank, and permits live-to-dead without the potential inequality. WireWalk.never_dead uses an infinite walk. Consequently its 193-span lower bound cannot simply be applied to every finite episode.

On any genuine finite six-window projection satisfying the step-prefix conditions, define extended potential V = p on a live leaf, V = 193+13(18-rank) on a dead leaf. Then 0 <= V <= 427, and V+13 <= 96 dx+V' on every projected transition. For live-to-dead, V' >= 206; for dead-to-dead the rank decreases by >=1. Dead-to-live is impossible. This gives a finite-segment inequality without assuming infinite continuation. It does not apply to a transition where the window or genuine Opp9 port is lost, or where a front is redefined.

Write L for actual width, x for the physical first-off-nine index, r=floor(L/2)-x, p=L mod 2, a=tau mod 4, and k=((a+3) mod 4)+4p. On the genuine GFFF clock, k advances modulo 8, and the pair width grows precisely at k=7. Therefore
    96(r'-r)+12(k'-k)=12-96 dx.
The corrected phase resource Q=96r+12k-V obeys Q' <= Q-1. For a finite episode starting at residual 6 and remaining >=6, T<=511 (427+84). The same proof applies to both original width parities.

Sharper residual bound: split a finite episode into j live-to-live clocks then at most d=18 clocks ending in dead leaves; if initially dead there are at most 17 clocks. The front is nondecreasing. Pair width gain is at most ceil((j+d)/8), so
    r_end-r_start <= ceil((j+d)/8)-max(0,ceil((13j-193)/96)) <=4.
For j<=14 this follows directly; j=15..24 check the two ceiling ranges; j>=25 use (13j-193)/96 >= (j-14)/8. Thus every such episode entering at residual 6 stays <=10. If every row is live the corresponding bound is <=8. These are conditional finite-projection bounds, not universal original-orbit bounds.

## 2. Constructive alternative: arbitrary port-matched scalar-stock absorption

Use ordinary folded raw pair coefficients q=0..18, true center c=absent or twice a digit. At a cut, l propagates from the head, h from the center. A cell x emits l'=(x+l)//10, h=(x+h')//10, u=(x+l)%10, v=(x+h')%10. The physical F successor coefficient is u+v; G is u+previous v (at the real head use the actual overflow digit 1). No clock is chosen externally.

Let s in {6,12}, e=[s>=10], s'=18-s. A true scalar terminal s^r (r>=1), with odd raw center s when present, has normalized digit s-9e and exact homogeneous F/G successor s'. The odd/even center is computed by the usual genuine width change.

To graft a stock at any specified physical cut with incoming low l and outgoing high h, choose bits b_0=l,b_1=h,b_{i+2}=1-b_i and terminate at b_m=b_{m+1}=e. Each of the four initial bit pairs reaches this terminal condition at a residue class modulo 4. Choose m>=2 in that class. Let a=1 for s=6 or a=7 for s=12. Stock cell i is a+10 b_i. Every source stock cell resets both carries to its category; the F successor is 2a+b_{i-1}+b_{i+1}=2a+1=w, where w=3 or 15. Matching terminal b_m=e preserves the scalar tail at F. If the next actual clock is G, the interior ghost cells emit s, and the ghost-to-scalar cut emits s exactly: the two unit carry perturbations cancel. The first ghost cell also emits s iff the incoming delay d satisfies d=(w-9e)+e-l_new. This condition is physically attainable through a single matched spacer (below). True center and all additional pair cells are preserved; original parity determines the newborn pair.

## 3. Explicit P53 phase-3 graft with zero seam loss

Let U3, U4, U5 be the 52-coefficient words below. U3 is the phase-3 prefix of the literal P53 anchor in 5de2c48be8be1bdd8c0cbe01f3f9a175727ffa72 (research/checkpoints/delayed-return-stock-seam/anchor.py). Verify the displayed finite prefix carry passes directly; they do not depend on the variable exponents. All words have positive leading raw coefficient, so each is realizable by a finite positive decimal integer: assign high digit min(9,q_i), low digit q_i-high_i, and the center c/2 if present.

For any k>=1, j>=1, r>=1, and initial parity p in {0,1}, take actual folded words with center s for p=1, absent otherwise. Superscripts on words are repetition.

A (retains Opp9 at phase 5):
    U3 9^k 5 [(11,11,1,1)^j (11,11,1)] 6^r
    -- F --> U4 9^k 12 3^m 12^r
    -- G --> U5 14 9^(k-1) 2 6^(m+r+p)
where m=4j+3. Actual cut ports before F are (1,0), before G (0,1). At F spacer 5 emits 12 (incoming low=1, high=1). On G its emitted pair is 2, and its high delay is 2, so first ghost 3 (low input 1) emits 6. Interior and terminal interface emit 6.

B (autonomous exit to scalar-18 outer body at phase 5):
    U3 9^k 2 [(17,17,7,7)^j (17)] 12^r
    -- F --> U4 9^k 6 15^m 6^r
    -- G --> U5 13 18^(k-1) 15 12^(m+r+p)
where m=4j+1. Actual cut ports before F are (1,0), before G (0,0). Spacer 2 emits 6. The G step collapses the entire remaining wire to 18 except its first cell (13); spacer emits 15; its high delay is 7, so first ghost 15 (low input 0) emits 12. Interior and terminal interface emit 12.

Both branches: F is genuinely flat since head q0=5, G genuinely grows since U4 starts 10. The initial realized integer is nonpalindromic (leading 5, trailing 0); the F image has opposite incoming carries at the first stock cell (normalized digits differ), so it is nonpalindromic. On G, trailing digit is 0 and new leading digit 1. The final center is s exactly if p=0, absent if p=1; F intermediate center is 18-s if p=1, absent otherwise. No padded or imaginary center. Stock length m is absorbed entirely; physical terminal inventory rises by m+p. The total of unspent stock and scalar terminal length rises by p, exactly the genuine half-width gain. This avoids the extra seam-cell loss of a direct graft without the spacer.

The branches are two different actual seed families, not discretionary transitions from the same root. A one-shot graft is not a regenerative orbit. Scalar 6/12 interior is locally invariant under either actual clock, so an untouched uniform terminal cannot regenerate an alternating 1/11 or 7/17 stock internally. A successful coupling must prove actual replenishment from a physical moving boundary or a growing nonhomogeneous body. The literal P53 speed rank still applies on each qualifying retained episode. In B the port failure occurs before its G step; this is a genuine switch outside the certificate, not an exception to its inequality.

## 4. Open closure target

Seek a real return from the phase-5 output to a phase-3 stock-bearing interface (not necessarily the same word, not necessarily fixed time), with enough stock+terminal inventory and width for the next return. Its true carry ports, real center and nonpalindromicity must hold at every intervening step. No such return is established here. An arbitrary initial choice of j is finite stock, not an unbounded timer; increasing j with a requested horizon is not an existence argument.

## 5. Exact regression, not a substitute for the algebraic proof

The following Python 3 script was executed locally, result: PASS 576 literal seeds, 1152 exact integer clocks, both true parities; no all-time claim. No local Lean 4.19 executable available. The finite-window arithmetic above follows the source certificate but the new derivations have not been kernel checked.

```python
U3=(5,2,3,12,16,2,15,10,9,7,18,8,15,9,1,14,0,3,10,0,17,17,9,3,3,10,9,2,8,11,7,11,14,18,9,9,5,15,11,3,4,17,12,12,8,13,11,0,1,18,8,12)
U4=(10,4,7,5,13,6,11,1,9,16,16,18,10,9,4,8,1,7,0,2,15,15,9,7,7,0,9,5,17,2,16,3,10,17,9,9,12,11,3,7,9,15,6,5,18,7,3,1,3,16,18,4)
U5=(1,5,11,12,9,10,8,3,11,6,14,16,10,0,14,12,9,8,7,2,8,12,5,17,14,7,9,14,13,10,9,10,4,9,8,0,3,5,5,10,17,5,12,11,14,16,10,4,4,10,16,13)
def fold(n):
    a=tuple(map(int,str(n))); m=len(a)//2
    return tuple(a[i]+a[-i-1] for i in range(m)),2*a[m] if len(a)%2 else None
def realize(q,c):
    high=tuple(min(9,x) for x in q); low=tuple(x-h for x,h in zip(q,high))
    return int(''.join(map(str, high+(() if c is None else (c//2,))+low[::-1])))
def raw_step(q,c):
    a=q+(() if c is None else(c,))+q[::-1]; d=[]; C=[0]
    for x in a:
        h,z=divmod(x+C[-1],10); d.append(z); C.append(h)
    if C[-1]: d.append(C[-1])
    m=len(d)//2
    return (tuple(d[i]+d[-i-1] for i in range(m)),2*d[m] if len(d)%2 else None,C[-1],C,d)
def audit(k,j,r,p,s):
    if s==6:
        D=5;B=(11,11,1,1)*j+(11,11,1);w=3;d1=12;z=(14,)+(9,)*(k-1)+(2,)
    else:
        D=2;B=(17,17,7,7)*j+(17,);w=15;d1=6;z=(13,)+(18,)*(k-1)+(15,)
    m=len(B)
    q=U3+(9,)*k+(D,)+B+(s,)*r;c=s if p else None
    n=realize(q,c);assert fold(n)==(q,c);assert str(n)!=str(n)[::-1]
    q1,c1,g1,C,d=raw_step(q,c)
    assert (C[52],C[2*len(q)+p-52])==(1,0)
    assert (q1,c1,g1)==(U4+(9,)*k+(d1,)+(w,)*m+(18-s,)*r,18-s if p else None,0)
    n=n+int(str(n)[::-1]);assert fold(n)==(q1,c1);assert str(n)!=str(n)[::-1]
    q2,c2,g2,C,d=raw_step(q1,c1)
    assert (C[52],C[2*len(q1)+p-52])==(0,int(s==6))
    assert (q2,c2,g2)==(U5+z+(s,)*(m+r+p),s if not p else None,1)
    n=n+int(str(n)[::-1]);assert fold(n)==(q2,c2);assert str(n)!=str(n)[::-1]
if __name__=='__main__':
    count=0
    for s in (6,12):
      for p in (0,1):
       for k in (1,2,3,7,18,53):
        for j in range(1,7):
         for r in (1,2,6,19): audit(k,j,r,p,s);count+=1
    print(f'PASS {count} literal seeds, {2*count} exact integer clocks, both true parities; no all-time claim')
```
