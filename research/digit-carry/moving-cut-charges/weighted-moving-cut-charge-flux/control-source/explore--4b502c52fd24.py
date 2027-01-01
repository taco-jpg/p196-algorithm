from itertools import product
ROWS='''0 :4667<9@@=02:A70B65B4B>9>8<A:46405 5B481?405
1 15:<=:37>;4239?79?;>==>55=;;95::45 :>=<97:45
2 2;16817?939479:@9;4:889;;7439<119; 1:859@09;
3 523<@2?:97B8?91>03:0AA933?87943392 40A;9<292
4 :475=6;19@@B:9481702??977:A>B866B4 81?4055B4
5 15;<9:83;6>@:0><98728<5A>89=>A><?= <97:45:>=
6 2;3601A72>9>12959A>4A4<?9B97:@:6<8 59@09;1:8
7 527<03>?590934B;9?9:>:5<0A9@1>1>4A ;9<29240A
8 :4?4179;;B0B69A40<02:1<42?0=4848:? 4055B481?
9 15::58A14;99?@7<4332324768648<<<97 :45:>=<97
10 2;11;A>39300<=@49664648><@<8A5659@ 09;1:859@
11 52333@97B60158=9B<<8<8A96>5B>;<;9< 29240A;9<'''
def dec(s):return tuple(ord(c)-48 for c in s)
O=[(dec(h),dec(b)) for _,h,b in (s.split() for s in ROWS.splitlines())]
def norm(q,c):
    cs=[c];ds=[]
    for a in q:
        c,d=divmod(a+c,10);cs.append(c);ds.append(d)
    return tuple(ds),tuple(cs)
def circ(q):
    for c in (0,1):
        d,a=norm(q,c)
        if a[-1]==c:return d,a[:-1]
    raise AssertionError(q)
def ports(q):
    l,A=circ(q); rr, bb=circ(q[::-1]);r=rr[::-1]
    # rightward reverse carry B_i at left edge of cell i = carry out toward i-1
    B=tuple(reversed(bb)) # reversed bb corresponds to incoming B_(i+1), shift by -1
    B=B[-1:]+B[:-1]
    assert all(r[i]==q[i]+B[(i+1)%len(q)]-10*B[i] for i in range(len(q)))
    return A,B,l,r

def test_outer():
    for t,(h,b) in enumerate(O):
        g=int(t%4==0);h1,b1=O[(t+1)%12];A,B,l,r=ports(b)
        ld,ac=norm(h,0);rd,bc=norm(h[::-1],B[0]);rd=rd[::-1]
        assert len(h)==34 and ac[-1]==A[0] and bc[-1]==g,(t,ac[-1],A[0],bc[-1],g)
        actual=tuple(ld[i]+(1 if i==0 else rd[i-1]) if g else ld[i]+rd[i] for i in range(len(h)))
        assert actual==h1,(t,actual,h1)
        assert all(b1[i]==l[i]+(rd[-1] if i==0 else r[i-1]) if g else b1[i]==l[i]+r[i] for i in range(len(b))),t
        assert tuple(l[i]+r[(i-g)%len(b)] for i in range(len(b)))==b1
    print('outer checks passed')

def inner_step(q,par,g):
    e=(par+g)//2; p1=(par+g)%2;d,_=circ(q);p=len(q)
    return tuple(d[(j+e)%p]+d[(p1+e-1-j)%p] for j in range(p)),p1

def check_in(q,par):
    return all(q[j]==q[(par-1-j)%len(q)] for j in range(len(q))) and (not par or q[0]%2==0)

def phase_orbit(q,n=24):
    r=q;par=0;out=[]
    for t in range(n):
        assert check_in(r,par);out.append((r,par));r,par=inner_step(r,par,int(t%4==0))
    return r,par,out

if __name__=='__main__':
    test_outer()

def seam_cycle(rows):
    from math import lcm
    T=lcm(12,len(rows));p=len(rows[0][0]);n=9*p
    dest=[]
    for t in range(T):
        q,par=rows[t%len(rows)];g=int(t%4==0);e=(par+g)//2
        A,B,L,R=ports(O[t%12][1]);l,a=circ(q)
        edges=[[] for _ in range(n)]
        for i in range(9):
            for j in range(p):
                if (A[i],B[i])!=(a[j],a[(par-j)%p]):continue
                for d in range(e+1):
                    if g and ((not d and R[(i-1)%9]!=l[(par-j)%p]) or (d and L[i]!=l[j])):continue
                    edges[i*p+j].append(((i+d)%9*p+(j+d-e)%p,d))
        dest.append(edges)
    alive=[set(i for i in range(n) if dest[t][i]) for t in range(T)]
    while True:
        changed=False
        for t in reversed(range(T)):
            nxt=alive[(t+1)%T];a={i for i in alive[t] if any(j in nxt for j,d in dest[t][i])}
            changed|=(a!=alive[t]);alive[t]=a
            if not a:return None
        if not changed:break
    s=next(iter(alive[0]));t=0;path=[];seen={}
    while (t,s) not in seen:
        seen[t,s]=len(path);j,d=next((j,d) for j,d in dest[t][s] if j in alive[(t+1)%T]);path.append((t,s//p,s%p,d));t=(t+1)%T;s=j
    return path[seen[t,s]:]

def macro(q):return phase_orbit(q,8)[0]

def scan(p,limit=100000):
    import random
    rng=random.Random(196+p)
    gen=product(range(19),repeat=(p+1)//2) if 19**((p+1)//2)<=limit else (tuple(rng.randrange(19) for _ in range((p+1)//2)) for _ in range(limit))
    memo=set();cycles=0;lengths={};num=0
    for h in gen:
        q=h+h[:p//2][::-1];visited={};v=q
        while v not in memo and v not in visited:
            visited[v]=len(visited);v=macro(v)
        if v in visited:
            cycle=list(visited)[visited[v]:];cycles+=1;lengths[len(cycle)]=lengths.get(len(cycle),0)+1
            rows=[]
            for w in cycle:rows.extend(phase_orbit(w,8)[2])
            # Try all 8-step phase offsets: outer anchored time mod12, common phase modulo 4.
            for shift in range(0,len(rows),8):
                path=seam_cycle(rows[shift:]+rows[:shift])
                if path:
                    print('HIT',p,cycle,path,flush=True);return cycle,path
        memo.update(visited);num+=1
    print('p',p,'inputs',num,'visited',len(memo),'cycles',cycles,'lengths',lengths,flush=True)

if __name__=='__main__':
    import sys
    for p in map(int,sys.argv[1:]):
        if scan(p,30000):break
