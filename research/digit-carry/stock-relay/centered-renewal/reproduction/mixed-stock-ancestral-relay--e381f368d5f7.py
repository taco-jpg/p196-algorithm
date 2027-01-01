"""Exact decimal mixed-stock relay; paper proof and arithmetic check, NOT Lean-verified.

P29-shaped relay with nonhomogeneous period 30 rather than (2,7).
Four independent u,v,w,k >= 0. Insert u,v,w copies at cuts 30,63,98
of PREFIX, concatenate MOTIF**k and EXIT, and take true middle digit 9.
Original decimal reverse-add has calendar FGFFFGFF (8 steps), ending at
A2 9^(u+13) B2 18^(v+5) C2 0^(w+9) 9^(30*k+13), middle digit 9.
All 9 rows have an odd paired coefficient in their fixed exterior, so
none can be palindromic. This is not an all-time certificate.

All-parameter proof: in each of the eight base transitions with k=1,
verify equality of the actual physical carry states on both sides of
each one-column stock and the whole 30-column motif. A physical F state
is (low entering carry, high leaving carry); a G state also contains
previous high output digit (1 at the true head). The paired emission is
low output + high output for F, low output + pending for G. Repeat or
remove the loop without changing its endpoints or true center. Apply
inductively at all eight rows. The base rows are obtained by exact
schoolbook addition of the complete symmetric raw column list, including
the actual low initial and high final carries, odd center, and overflow.
Thus the cut checks prove arbitrary widths, not only the sample runs.
A canonical integer realizing the initial folded word is obtained with
high digit min(q,9), low digit max(q-9,0), and middle digit 9.

The new root family is predecessor-free: original F inverse prefix
reachability is empty after 18 columns, and G inverse prefix reachability
is empty after 3 columns, independently of all four multiplicities.
This excludes recurrence to this root, not its forward orbit.

Why change the alternating stock? For each history G F^j, 0<=j<=4,
the exact relaxed-boundary carry product restricted to output (2,7)*
is a DAG. Longest ordinary paired paths are 3,5,10,11,12 respectively.
At most one additional paired column can arise from the true center of
an odd growth source. At most four consecutive F steps are possible:
for a positive head coefficient q, a genuine F changes it to 2*q+h,
h in {0,1}, and requires q+h<=9. Hence at time >=5 a (2,7) stock
has length <=13 (in particular <=12 if an even number of columns).
For an even target with exact suffix [16]+(2,7)^(k+1), imposing the true
odd-source G terminal and even F terminals sharpens k<=3. The graph
computation below is exhaustive over carry states, not a width scan.

The period-30 witness was obtained by a G F^3 G product, with both
physical exterior states, three independent repeat cuts, and the
actual odd-to-even and even-to-odd terminals; then one F ancestor was
added. The P29 phase-10 head was reconstructed from the accessible
P29NeutralOddRelay.lean (blob 825dd6e6109a599758e75a52b43ffb4427d60883),
not read from the unavailable d107e073... commit. No P53 return or
finite-root cofinality is established. The last output has consumed its
nonhomogeneous resource; regeneration is the missing implication.
"""
from collections import defaultdict, deque
from itertools import product
from functools import lru_cache

PREFIX = [5,6,15,7,17,2,4,16,16,6,7,8,5,8,15,15,7,18,16,4,17,17,5,6,5,8,16,14,4,4,9,9,9,9,12,14,18,7,8,6,6,8,17,4,15,17,17,14,18,5,6,17,6,12,14,6,6,15,18,6,18,18,18,18,18,18,18,18,18,6,18,15,6,6,9,12,16,16,16,5,8,15,7,18,5,5,7,8,16,5,18,7,9,5,8,9,14,14,9,4,2,7,10,4,5]
MOTIF = [3,4,10,4,9,0,1,14,4,9,2,3,10,2,13,12,4,1,9,17,9,11,10,11,4,1,2,10,4,5]
EXIT = [3,4,10,4,9,0,1,3,10]
CUTS = [30,63,98]
A2 = [4,13,9,10,2,2,11,9,11,6,14,9,4,16,1,11,10,10,7,12,7,2,18,6,18]
B2 = [0,12,0,16,11,6,11,8,8,7,17,2,14,9,4,12,7,9,7,16,16,8,9,5,14]
C2 = [14,5,9,8,16,16,7,9,7,12,4,9,14,2,17,7,8,8,11,6,11,16,0,12,1]
CLOCK = (0,1,0,0,0,1,0,0)

def step(q,z):
    raw=q+([] if z is None else [2*z])+q[::-1]
    carry=[0]; digits=[]
    for a in raw:
        c,d=divmod(a+carry[-1],10);carry.append(c);digits.append(d)
    g=carry[-1]
    def state(i):
        p=(carry[i],carry[len(raw)-i])
        return p+(1 if i==0 else digits[len(raw)-i],) if g else p
    if g:digits.append(1)
    m=len(digits)//2
    return [digits[i]+digits[-1-i] for i in range(m)],digits[m] if len(digits)%2 else None,g,state

def seed(u,v,w,k):
    q=PREFIX[:]
    for i,n in reversed(list(zip(CUTS,(u,v,w)))):q[i:i]=[q[i]]*n
    return q+MOTIF*k+EXIT

def target(u,v,w,k):
    return A2+[9]*(u+13)+B2+[18]*(v+5)+C2+[0]*(w+9)+[9]*(30*k+13)

def numeral(q,z):
    return int(''.join(map(str,[min(a,9) for a in q]+([] if z is None else [z])+[max(a-9,0) for a in q[::-1]])))

def fold(n):
    d=list(map(int,str(n)));m=len(d)//2
    return [d[i]+d[-1-i] for i in range(m)],d[m] if len(d)%2 else None

def verify_relay():
    q=seed(0,0,0,1);z=9;i=len(PREFIX)
    assert [PREFIX[j] for j in CUTS]==[9,18,9]
    for t,g in enumerate(CLOCK):
        assert q[0]>0 and any(a%2 for a in q[:18])
        Q,Z,G,state=step(q,z);assert G==g
        for j in CUTS:assert state(j)==state(j+1)
        assert state(i)==state(i+30)
        q,z=Q,Z
    assert q==target(0,0,0,1) and z==9 and any(a%2 for a in q[:18])
    for uvwk in [(0,0,0,0),(0,0,0,1),(1,2,3,2),(7,3,2,0),(9,12,4,3)]:
        q=seed(*uvwk);z=9;n=numeral(q,z)
        assert fold(n)==(q,z)
        for g in CLOCK:
            assert str(n)!=str(n)[::-1]
            q,z,G,_=step(q,z);assert G==g
            n+=int(str(n)[::-1]);assert fold(n)==(q,z)
        assert q==target(*uvwk) and z==9 and str(n)!=str(n)[::-1]
    print('FGFFFGFF: 32 repeat-loop checks, exact final shape, 5 integer witnesses PASS')

def transitions(g):
    out=defaultdict(list)
    for l,r,p,q,h in product(range(2),range(2),range(10) if g else [0],range(19),range(2)):
        if (q+h)//10!=r:continue
        low=(q+l)%10;high=(q+h)%10
        s=(l,r,p) if g else (l,r)
        t=((q+l)//10,h,high) if g else ((q+l)//10,h)
        out[low+(p if g else high)].append((s,t,q))
    return out
F,G=transitions(0),transitions(1)

def verify_rootless():
    for g,tab,initial,expected in [(0,F,(0,0),18),(1,G,(0,1,1),3)]:
        S={initial}
        for i,b in enumerate(PREFIX,1):
            S={t for s,t,_ in tab[b] if s in S}
            if not S:break
        assert not S and i==expected and i<CUTS[0]
    print('rootless: F prefix length 18; G prefix length 3 PASS')

@lru_cache(None)
def lift(b,j):
    if j==0:return tuple(((s,),(t,)) for s,t,_ in G[b])
    return tuple((ss+(s,),tt+(t,)) for s,t,q in F[b] for ss,tt in lift(q,j-1))

@lru_cache(None)
def terminal(b,j):
    # Odd G source creates the last even target pair; later F ends even.
    if j==0:
        return frozenset(((l,r,p),) for l,r,p,z in product(range(2),range(2),range(10),range(10)) if (2*z+l)//10==r and (2*z+l)%10+p==b)
    return frozenset(ss+(s,) for s,t,q in F[b] if t[0]==t[1] for ss in terminal(q,j-1))

def verify_alternating_bound():
    longest=[];suffix=[]
    for j in range(5):
        adj=defaultdict(set);rev=defaultdict(set);nodes=set()
        for i,b in enumerate((2,7)):
            for s,t in lift(b,j):
                a,c=(i,s),(1-i,t);adj[a].add(c);rev[c].add(a);nodes.update((a,c))
        indeg={s:len(rev[s]) for s in nodes};todo=deque(s for s in nodes if not indeg[s]);rank={s:0 for s in nodes};seen=0
        while todo:
            s=todo.popleft();seen+=1
            for t in adj[s]:
                rank[t]=max(rank[t],rank[s]+1);indeg[t]-=1
                if indeg[t]==0:todo.append(t)
        assert seen==len(nodes)
        longest.append(max(rank.values()))
        # m alternating target columns, last is terminal extra 7.
        S={(1,s) for s in terminal(7,j)};m=1;ok=[]
        ends16={t for _,t in lift(16,j)}
        while S:
            if m%2==0 and any(s in ends16 for _,s in S):ok.append(m)
            S={v for s in S for v in rev[s]};m+=1
        suffix.append(max(ok,default=0))
    assert longest==[3,5,10,11,12] and suffix==[2,2,6,8,6]
    print('alternating ancestry ordinary-path bounds',longest,'even suffix bounds',suffix,'PASS')

if __name__=='__main__':
    verify_relay();verify_rootless();verify_alternating_bound()
