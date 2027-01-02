from itertools import product
S=(0,0,1); U=(1,1,1); V=(1,1,0)
Q={'C':(1,2,1,9,18,9,0),'A':(1,1),'B':(1,2,1),'D':(1,2,2,1),'H':(1,2,2,2,2,1),'L':(1,2,2,2,2,2,2,1)}
R={'C':(11,11,10,8,8,10,0),'A':(11,0),'B':(11,11,0),'D':(11,11,11,0),'H':(11,)*5+(0,),'L':(11,)*7+(0,)}
PATH={'C':(S,U,(0,1,1),(9,1,1),(9,1,1),V,(0,0,0)),'A':(S,V),'B':(S,U,V),'D':(S,U,U,V),'H':(S,)+(U,)*4+(V,),'L':(S,)+(U,)*6+(V,)}

def step(a):
    out=bytearray();c=0
    for x,y in zip(a,reversed(a)):
        c,d=divmod(x+y+c,10);out.append(d)
    if c:out.append(c)
    return out

def split(p):
    lo=bytearray(x//2 for x in p); hi=bytearray(x-y for x,y in zip(p,lo)); assert p[-1]%2==0
    if p[0]==10:lo[0]=1;hi[0]=9
    return lo+hi[-2::-1]

def long_branch(w):
    q=bytearray(x for t in w for x in Q[t]); path=[s for t in w for s in PATH[t]]
    low=bytearray(s[0] for s in path); high=bytearray(x-y for x,y in zip(q,low)); n=low+high[::-1]
    p=bytearray()
    for i,((l,a,b),(x,u,v)) in enumerate(zip(path,path[1:])):
        assert 10*u+v==high[i+1]-l+10*b+a
        p.append(l+10*u-a)
    l,a,b=path[-1];p.append(l+10*b-a);assert p[-1]==0 and p[0]==10
    return split(p),n

def short_branch(w):
    r=bytearray(x for t in w for x in R[t]); a=b=0;lo=bytearray();hi=bytearray();p=bytearray()
    for q in r[:-1]:
        e=q%2; diff=e*(1-2*a); l=(q-diff)//2;h=(q+diff)//2
        if not 0<=l+10*b-a<=18:return None
        lo.append(l);hi.append(h);p.append(l+10*b-a);a,b=b,a^e
    assert r[-1]==0
    if a:return None
    p.append(10*b);n=lo+bytearray([0])+hi[::-1]
    assert p[0]==5
    return split(p),n

def check(w,rank=None):
    u,n=long_branch(w);m=step(n);W=len(m)
    assert len(n)==W==2*sum(map(lambda t:len(Q[t]),w)) and len(u)==W-1 and step(u)==n
    assert all(x!=x[::-1] and x[-1] for x in (u,n,m))
    v=short_branch(w);even=valid(w)
    assert (v is not None)==even
    if v:
        a,b=v;assert len(a)==len(b)==W-1 and step(a)==b and step(b)==m
        assert all(x!=x[::-1] and x[-1] for x in (a,b))
    if rank:
        modulus=10**rank-1
        for t in range(8):
            rem=0
            for x in reversed(m):rem=(10*rem+x)%modulus
            assert rem==0 and m!=m[::-1],(rank,t,rem)
            if t<7:m=step(m)
    return W,even

MAP={'A':(1,0,None),'H':(1,0,None),'B':(2,1,0),'C':(2,1,0),'D':(None,2,1),'L':(None,2,1)}
def valid(w):
    s=0
    for t in w:
        s=MAP[t][s]
        if s is None:return False
    return s!=2

def switch(t,m):
    d=len(Q[t]);q=10**m-1
    for u in range(m+1):
        for v in range(m+1):
            if (d*(1+2*u)+6*v)%m==0:
                word=t*(1+2*u)+'B'*(2*v)
                assert len(word)>0
                return word*q
    raise AssertionError('no block')

def repair(w,m):
    assert w.startswith('CB') and all(w[i+1]=='B' for i,t in enumerate(w) if t=='C') and w.endswith('B')
    s=0;out=[];last='';fixes=0
    for t in w:
        if MAP[t][s] is None:
            assert last!='C' and t in 'AHDL'
            out.append(switch('D' if s==2 else 'A',m));s=1;fixes+=1
        out.append(t);s=MAP[t][s];last=t
    if s==2:out.append(switch('D',m));fixes+=1
    return ''.join(out),fixes

def residues(w,m):
    _,n=long_branch(w);n=step(n);q=10**m-1;out=[];W=len(n);widths=[]
    for t in range(8):
        r=0
        for d in reversed(n):r=(10*r+d)%q
        out.append(r);widths.append(len(n)-W);assert n!=n[::-1]
        if t<7:n=step(n)
    assert widths==[0,0,0,0,1,1,2,2]
    return out

if __name__=='__main__':
    n=b=0
    for k in range(4):
        for rest in product(Q,repeat=k):
            _,v=check('C'+''.join(rest));n+=1;b+=v
    print('PASS',n,'exact sample words;',b,'both branches',flush=True)
    for m in (3,4):
        for w in ('CBDB','CBAHBB','CBDLB','CBABCBHB'):
            v,k=repair(w,m);assert valid(v);assert residues(w,m)==residues(v,m)
            W,yes=check(v);assert yes
            print('PASS rank-neutral repair',m,w,'width',W,'insertions',k,flush=True)
