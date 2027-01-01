# Affine periodic wall return synthesis — 2026-12-31

**No decimal Lychrel witness established. No new Lean verification is claimed.** Diagnostic and paper-level research only; no active Lean source changes.

The original proposition is Lychrel196.DecimalLychrelExistence in lean/P196/Foundations/LychrelDigitSums.lean. For a complete symmetric coefficient word q (sum of reflected decimal digits, canonical positive outer coefficient, even coefficient at an actual odd center), normalize from the real least significant end: carry c=0, output (q_i+c)%10, update c=(q_i+c)/10, append final carry if nonzero. Call the resulting full digit word D(q); the exact successor Phi(q)=D(q)+reverse(D(q)) componentwise. Every admissible q is realized by an actual positive decimal n (split each pair as max(0,q_i-9) and the remainder, and halve the actual center). If Phi^T(q(k))=q(k+1) for every k>=0 and every D(Phi^j(q(k))) is nonpalindromic for 0<=j<T, then step(n), where n realizes q(0), is a genuine finite Lychrel seed. This is a conditional paper argument; no witness is supplied.

Full-word affine-segment and periodic-segment checks were implemented with exact carry stabilization, affine boundary comparisons, reversal phase, and a uniform digit-mismatch safety witness. 10,000 ordinary integer comparisons passed. A further 1,853 symbolic periodic steps were cross-checked at k=0,1,2,9,30 (147 trials conservatively rejected). No affine return candidate in 32,000 structured random trials or 10,000 periodic-interior trials.

## Native f4 continuation

Read exact Git blobs 46e7fa07eba49cd88a456e5e7a2d902f28186f17 (MultiwallRecharge) and 75932ab0c391ae32e8d3db6969a8e54d49e7dc61 (MultiwallRechargeEndpoints). These are blob IDs, not commit IDs. Independently reproduced the 139-step actual transition for (u,v)=(0,0),(1,0),(0,1),(8,19),(30,30), including true odd center 2 at exit. Both extreme stocks at exit shrink in the continuation tested with u=v=100; both disappear by t=264 after recharge. This does not exclude other parameter choices or variable-duration renewal.

The P53 first-nine-band low carry schedule is (1,0,0,1,0,1,0,1,1,0,1,0), growth GFFF repeated. W0 returns locally after 12 clocks shifted +3, whereas the real folded halfwidth grows only 3/2 per 12 clocks. For the complete even word P0 9^m W0 18^a, the 24-clock return P0 9^(m+6) W0 18^(a-3) was reproduced at (m,a)=(15,20),(40,50),(100,100). This is a finite timer. A slower compatible wall with T divisible by 24 and drift d in [0,T/8] would be a genuine candidate for the full uniform return, with left stock gain d and center stock gain T/8-d. 2,020,000 local diagnostic trials across all ten even scalar phases found no such wall. The original faster W0 cycle was recovered.

## Exact bounded constraint experiment

T=24, shift=3, moves at clocks 7,15,23. All phase rows independent, true incoming/outgoing carry bits, fixed left 9 and right even scalar cycle, exact closing equation. Solver responses (12s timeout): b=18 width12 UNSAT; b=0 width16 UNSAT; b=18 width24 UNKNOWN; b=4 width16 UNKNOWN; b=6 width16 UNKNOWN. UNSAT is not a kernel-checked certificate or an all-width exclusion. No SAT model was obtained.

Reproducible SMT-LIB generator (Python 3; run output with Z3). The bitvector width 5 is exact: q+carry<=19 and sum of normalized digits<=18.

```python
import sys
LC=(1,0,0,1,0,1,0,1,1,0,1,0)
def bulk(b,t):
    if b in (0,18): return b
    for _ in range(t%6): b=2*b if b<9 else 2*(b-9)
    return b
def query(b,N,T=24,shift=3,timeout=12000):
    a=['(set-logic QF_BV)',f'(set-option :timeout {timeout})']
    def var(k,t,i): return f'{k}_{t}_{i+2}'
    def bv(n): return f'(_ bv{n} 5)'
    def add(x,y): return f'(bvadd {x} {y})'
    def eq(x,y): a.append(f'(assert (= {x} {y}))')
    def Q(t,i):
        return bv(9 if i<0 else bulk(b,t)) if not 0<=i<N else var('q',t%T,i)
    def L(t,i): return var('l',t,i)
    def H(t,i): return var('h',t,i)
    def cin(x): return f'(ite {x} {bv(1)} {bv(0)})'
    def cout(x): return f'(ite {x} {bv(10)} {bv(0)})'
    for t in range(T):
        for i in range(N):
            q=Q(t,i)
            a.append(f'(declare-const {q} (_ BitVec 5))')
            a.append(f'(assert (bvule {q} {bv(18)}))')
        for i in range(-2,N+3):
            a.extend([f'(declare-const {L(t,i)} Bool)',f'(declare-const {H(t,i)} Bool)'])
    for t in range(T):
        g=int(t%4==0);s=((t+1)*shift)//T-(t*shift)//T
        eq(L(t,-2),'true' if LC[t%12] else 'false')
        eq(H(t,-2),'false' if LC[t%12] else 'true')
        eq(H(t,N+2),'true' if bulk(b,t)>=10 else 'false')
        for i in range(-2,N+2):
            q=Q(t,i)
            eq(L(t,i+1),f'(bvuge {add(q,cin(L(t,i)))} {bv(10)})')
            eq(H(t,i),f'(bvuge {add(q,cin(H(t,i+1)))} {bv(10)})')
        for i in range(-1,N+1):
            j=i+s;k=j-g
            x=f'(bvsub {add(Q(t,j),cin(L(t,j)))} {cout(L(t,j+1))})'
            y=f'(bvsub {add(Q(t,k),cin(H(t,k+1)))} {cout(H(t,k))})'
            eq(Q(t+1,i),add(x,y))
    return '\n'.join(a)+'\n(check-sat)\n'
if __name__=='__main__': print(query(*map(int,sys.argv[1:3])))

```

## Remaining obligation

Obtain an actual model at a viable speed or a variable-time physical reset of the recovered recharge. A local model is not sufficient: splice it into the complete physical word, verify the actual center and all carry states, prove the parameter-uniform return with safety, then kernel-check the original Lean existence statement. No proof of existence, no conclusion about 196, no assumption of an unverified theorem.
