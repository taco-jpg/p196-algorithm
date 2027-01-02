# Exact period-24 return filter for precision-seven middle cycle

2027-01-01. Independent follow-up to global-binary-carry-nonclosure-20270101.md at d0c384a524a19522b45249c5908c39fd1d463bca and precision-seven-physical-middle-relay-20270101.md. Current README reports unresolved. No existence proof, no Lean kernel replay. This is a fixed-calendar exact-return exclusion, not an exclusion of arbitrary middle/cap dynamics.

## 1. Necessary closed-path filter at every depth

The prior 12-clock normalized middle magnitude cycle has growth bits
  010010001100
and reverses the middle sign. Two laps give a 24-clock positive-sign return with total growth eight and B multiplied by 10^4. At the phase-zero root, p=3+2v, B=132*10^v, C<0, A>0, v>=0. An exact scaled macro return requires
  (p,A,B,C) -> (p+8,10^8 A,10^4 B,C).
The ordinary separated three-lump integer is A*10^(2r)+B*10^r+C, with sufficient actual gap r. This return is the balanced scaling of the known physical reversal formula.

Use prior cap coordinates X=A-1+e,Y=C+ed,d=10^p,e=[C<0]. At phase zero e=1, X=A, Y=C+d. For k<=p, D=10^k, define a=Y mod D, b=floor(X/(d/D)). On an actual admissible transition with genuine growth g, the previously proved necessary projection is
  aa=(a+rev_k(b)) mod D,
  h=b+rev_k(a)+c, c in {0,1}, floor(h/D)=g,
  bb=h mod D (g=0), or D/10+floor((h mod D)/10) (g=1).
Require b,bb>=D/10. For a true scaled macro return, X_24=10^8 X_0, Y_24=Y_0+(10^8-1)d, d_24=10^8 d. Therefore (a_24,b_24)=(a_0,b_0) for EVERY k<=p. This is stronger than belonging to a recurrent SCC: a path must return to the identical projected root after exactly 24 edges, not a larger multiple. Refinement projection from depth k+1 to k is (a,b)->(a mod 10^k, floor(b/10)), and maps each admissible edge to an admissible edge with the same growth bit, by ordinary addition columns. Thus keeping only edges lying on actual projected 24-returns and refining only those edges is exhaustive for this necessary condition. At k=p the root projection is the complete pair (Y,X); no unenumerated interior root digits remain.

## 2. Executed results

An independent C++ integer implementation retained the following root counts and phase-labelled edge counts. Python independently agreed at depths 1 through 15.

| depth | returning roots | edges on returning paths |
|---:|---:|---:|
|1|1|24|
|2|1|24|
|3|5|94|
|4|12|326|
|5|27|540|
|6|72|1996|
|7|102|2808|
|8|166|4636|
|9|99|3530|
|10|160|4412|
|11|138|3704|
|12|105|2890|
|13|106|2876|
|14|99|2706|
|15|117|3650|
|16|156|5034|
|17|215|6216|
|18|321|9408|
|19|320|9158|

At depth one the only returning root is (2,3); at depth two it is (72,37). In particular all exact returns must begin with cap head 37 and tail 72. The earlier depth-seven graph had 167 recurrent roots for this middle phase; imposing the exact period cuts that to 102. At depth 19 there are only 320 pairs of 19-digit exterior blocks for arbitrary p>=19; this is a finite necessary filter, not a physical realization.

At every possible odd p from 3 through 19, reconstruct all roots A=b, B=132*10^((p-3)/2), C=a-10^p, and reject unless (A+C)%11=0 (B is already a multiple of 11; this is exactly divisibility for every gap r). Test the genuine signed reversal and actual growth bits, including opposite-sign and separation conditions.

| p | full roots | divisible roots | longest matched prefix | complete 24-clock laps |
|---:|---:|---:|---:|---:|
|3|5|1|1|0|
|5|27|3|2|0|
|7|102|9|13|0|
|9|99|10|4|0|
|11|138|14|4|0|
|13|106|11|5|0|
|15|117|9|4|0|
|17|215|20|13|0|
|19|320|26|14|0|

226 independent literal integer reverse-and-add checks agreed with the signed-triple formulas, using r=p+12. No candidate even completes the specified physical lap among the exact-return projected roots. This excludes the proposed precision-seven 24-clock growing scaled renewal for p<=19, not merely a random sample. The proof of exhaustion is the depth-p projection identity; the finite census is computational evidence, not kernel checked. The exact scaling from the earlier checkpoint also excludes balanced scaled copies of a presentation in this range. It does not exclude longer macros, different middle cycles, or p>=21 with no such smaller presentation.

## 3. Reproducer (Python 3, standard library)

This reproduces the graph and performs the exact literal checks. Depth 19 may take several minutes. No network access required.

```python
from collections import defaultdict
from functools import lru_cache
GROW=(0,1,0,0,1,0,0,0,1,1,0,0)*2
@lru_cache(None)
def rv(n,k): return int(str(n).zfill(k)[::-1])
def step(a,b,g,k):
    D=10**k; aa=(a+rv(b,k))%D
    for c in (0,1):
        h=b+rv(a,k)+c
        if h//D==g:
            bb=D//10+(h%D)//10 if g else h%D
            if bb>=D//10: yield aa,bb
def prune(H):
    G=defaultdict(set); n=0
    for root in H[0]:
        S=[{root}]
        for t in range(24):
            S.append({v for u in S[-1] for v in H[t].get(u,())})
            if not S[-1]: break
        if len(S)!=25 or root not in S[-1]: continue
        n+=1; T={root}
        for t in range(23,-1,-1):
            U=set()
            for u in S[t]:
                for v in H[t].get(u,()):
                    if v in T: G[t,u].add(v); U.add(u)
            T=U
    return G,n,sum(map(len,G.values()))
def audit(roots,p):
    admit=best=full=checks=0
    for y,x in roots:
        A=x; B=132*10**((p-3)//2); C=y-10**p; P=p
        if (A+C)%11: continue
        admit+=1; gap=10**(p+12); n=A*gap**2+B*gap+C
        for t,g in enumerate(GROW):
            d=10**P; e=int(C<0); f=int(B<0 or (B==0 and C<0))
            if not(d//10<=A-f<d and -d<C<d and -d<B-e<d and B!=0 and (B>0)==(C<0)): break
            U,V,W=rv(C%d,P)+e,rv((B-e)%d,P)+f-d*e,rv(A-f,P)-d*f
            if (A,B,C)==(U,V,W): break
            assert n==A*gap**2+B*gap+C and len(str(n))==2*(p+12)+P
            assert n%11==0 and str(n)!=str(n)[::-1]
            a,b,c=A+U,B+V,C+W
            gg=int(a-int(b<0 or (b==0 and c<0))>=d)
            nn=n+int(str(n)[::-1]); assert nn==a*gap**2+b*gap+c
            checks+=1
            if gg!=g: break
            A,B,C,P=a,b,c,P+gg; n=nn
        else: t=24; full+=1
        best=max(best,t)
    return admit,best,full,checks
H=[defaultdict(set) for _ in GROW]
for t,g in enumerate(GROW):
    for a in range(10):
        for b in range(1,10): H[t][a,b].update(step(a,b,g,1))
for k in range(1,20):
    G,n,e=prune(H); roots=[(a,b) for t,(a,b) in G if t==0]
    print(k,n,e,flush=True)
    if k>=3 and k%2: print('literal',audit(roots,k),flush=True)
    if not G or k==19: break
    rv.cache_clear(); P=10**k; H=[defaultdict(set) for _ in GROW]
    for (t,(a,b)),vs in G.items():
        for i in range(10):
            for j in range(10):
                x=a+i*P; y=b*10+j
                for xx,yy in step(x,y,GROW[t],k+1):
                    if (xx%P,yy//10) in vs: H[t][x,y].add((xx,yy))
```

## 4. Lean 4.19 finite projection draft (not compiled)

```lean
import Lean
namespace PrecisionSevenFixed24
def calendar : List Nat :=
  [0,1,0,0,1,0,0,0,1,1,0,0,0,1,0,0,1,0,0,0,1,1,0,0]
def rev : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => n%10*10^k + rev k (n/10)
def step (k g : Nat) (s : Nat × Nat) : List (Nat × Nat) :=
  let D := 10^k
  let a := (s.1+rev k s.2)%D
  ([0,1] : List Nat).filterMap fun c =>
    let h := s.2+rev k s.1+c
    let b := if g=1 then D/10+(h%D)/10 else h%D
    if h/D=g ∧ D/10≤b then some (a,b) else none
def lap (k : Nat) (s : Nat × Nat) : List (Nat × Nat) :=
  calendar.foldl (fun ss g => (ss.flatMap (step k g)).eraseDups) [s]
def roots (k : Nat) : List (Nat × Nat) :=
  let D := 10^k
  ((List.range D).flatMap fun a =>
    ((List.range D).filter fun b => D/10≤b).map fun b => (a,b)).filter
      fun s => (lap k s).contains s
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem depthOne : roots 1 = [(2,3)] := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem depthTwo : roots 2 = [(72,37)] := by decide
end PrecisionSevenFixed24
```

The Lean draft proves only the first two finite root identities if accepted; it does not formalize the projection lemma or high-depth census. Lean executable was absent locally. Serotine registration returned AGENT_LIMIT. No all-time seed, no paid credits, Work or Codex.
