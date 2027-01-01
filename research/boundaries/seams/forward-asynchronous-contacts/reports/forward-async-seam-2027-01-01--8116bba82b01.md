# Forward two-phase homogeneous-run seam obstruction (2027-01-01)

Status: analytic reduction and executable finite certificate; **not Lean-checked, not existence**. The supplied #963 packet was not retrievable (commit 422, issue 404); guard conditions below are the ones supplied in the task.

Use post-GG boundaries: each macro is FFFGG = 00011. Let A=[1,4,4,4,9], B=[1,4,4,6,14 or 15]. If actual folded raw input is A + u + r^k + T with |u|<=2, r in 0..18 and k>=21 noncentral paired columns, it cannot perform two successive actual FFFGG macros A->B->A. T arbitrary, either width parity. This is a restricted obstruction, not a claim about arbitrary nonuniform bodies.

Low/high carries: l[0]=0, l[i+1]=(q[i]+l[i])//10, h[i]=(q[i]+h[i+1])//10. Output digits a[i]=q[i]+h[i+1]-10*h[i], b[i]=q[i]+l[i]-10*l[i+1]. F emits a[i]+b[i]; G emits 1+b[0], then a[i-1]+b[i]. Across a uniform r-run interior carries are forced 0 for r<9, forced 1 for r>9, and transmitted bits for r=9. Pad a known prefix P by three r's; the high carry at the artificial right boundary may be either bit for r=9, otherwise the forced value. Compute prefix outputs; the last two agree, R. Trim trailing R's from the prefix. The actual output starts with that prefix followed by a uniform R-run of length at least k-2: at most one source run column is lost at each end. This holds even if the run abuts the center because only the noncentral interior is used. Each of ten steps starts with >=3 known paired run columns. Independently chosen carry bits overapproximate actual realizable continuations, so exclusion is rigorous for every T.

For m paired columns, true even terminal h[m]=l[m]; odd center q[m]=2d, z=(q[m]+l[m])%10, h[m]=(q[m]+l[m])//10. F preserves parity with odd center raw 2z. G even->odd appends center 2a[m-1]; G odd->even appends last pair a[m-1]+z. No external clock or fake terminal.

Finite certificate (Python 3):
```python
from itertools import product
A=(1,4,4,4,9)
def advance(P,r,h):
    q=list(P)+[r]*3
    l=[0]
    for x in q: l.append((x+l[-1])//10)
    H=[h]
    for x in q[::-1]: H.append((x+H[-1])//10)
    H=H[::-1]
    a=[x+H[i+1]-10*H[i] for i,x in enumerate(q)]
    b=[x+l[i]-10*l[i+1] for i,x in enumerate(q)]
    g=H[0]
    s=([1+b[0]]+[a[i-1]+b[i] for i in range(1,len(q))]) if g else [x+y for x,y in zip(a,b)]
    R=s[-1]
    assert s[-2]==R
    while s and s[-1]==R: s.pop()
    return tuple(s),R,g
def macro(P,r):
    states={(tuple(P),r,'')}
    for _ in range(5):
        new=set()
        for p,x,c in states:
            for h in ([0,1] if x==9 else [int(x>=10)]):
                pp,xx,g=advance(p,x,h)
                new.add((pp,xx,c+str(g)))
        states=new
    return states
def head(p,r): return (p+(r,)*5)[:5]
def isB(p): return p[:4]==(1,4,4,6) and p[4] in (14,15)
for d in range(3):
    first=ret=0
    for v in product(range(19),repeat=d+1):
        for p,r,c in macro(A+v[:-1],v[-1]):
            if c=='00011' and isB(head(p,r)):
                first+=1
                for p2,r2,c2 in macro(p,r):
                    if c2=='00011' and head(p2,r2)==A: ret+=1
    print(d,first,ret)
    assert first==[4,32,559][d] and ret==0
```

Observed local run: accepted first-macro input/endpoint counts 4,32,559; zero two-macro returns. Independent exact carry/center formula vs literal integer n+int(str(n)[::-1]) on 20,000 random positive integers; 4,560 long-run realizations (both parities, all 19 run types, seam lengths 0..2, arbitrary random terminal) for 45,600 literal transitions, none violating the obstruction. These numerical checks are not themselves the all-width proof.

Forward pivot: independent expanding interior substitutions cannot implement width growth on fixed physical coordinates: F/G emit one raw symbol per old noncentral index; extra folded columns arise at the true center. Any asynchronous retile must track cut displacement D_i, with tile length change D_(i+1)-D_i. A valid next architecture needs shorter or nonuniform runs near the guard and an endogenous boundary-transport rule. No inductive seed established.
