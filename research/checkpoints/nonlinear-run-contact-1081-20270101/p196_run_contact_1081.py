"""Independent exact integer replay of run-contact formulas (not a Lean proof)."""
from itertools import product

def raw(n):
    d = list(map(int, str(n)))
    return tuple(a+b for a,b in zip(d,d[::-1]))

def realize(q):
    d = [0]*len(q)
    for i in range(len(q)//2):
        d[i] = min(9,q[i]); d[-1-i] = q[i]-d[i]
    if len(q)%2: d[len(q)//2]=q[len(q)//2]//2
    assert d[0]>0
    n=int(''.join(map(str,d)))
    assert raw(n)==q
    return n

def step(n): return n+int(str(n)[::-1])
def pal(n): return str(n)==str(n)[::-1]

def inverse_f(y):
    a=d=0; left=[]
    for v in y[:len(y)//2]:
        solutions=[]
        for q in range(19):
            for c in range(2):
                b=(q+a)//10
                if (q+c)//10==d and (q+a)%10+(q+c)%10==v:
                    solutions.append((b,c,q))
        assert len(solutions)==1
        a,d,q=solutions[0]; left.append(q)
    if len(y)%2==0:
        if a!=d:return None
        center=[]
    else:
        if a!=0 or y[len(y)//2]!=16:return None
        center=[8+10*d]
    return tuple(left+center+left[::-1])

def inverse_g(y):
    L=len(y)
    if L%2 or any(y[i]!=y[i+1] for i in range(1,L-1,2)):return None
    return tuple(16 if i%2==0 else (0 if y[i]==7 else 18) for i in range(L-1))

def check():
    cases=clocks=contacts_count=root_only=0
    for L in range(4,23):
        for half in product((0,1),repeat=(L+1)//2):
            b=half+half[::-1] if L%2==0 else half+half[-2::-1]
            if b[:2]!=(0,0) or not any(b):continue
            if L%2 and b[L//2]==0:continue
            if any(b[i-1]==b[i+1]!=b[i] for i in range(1,L-1)):continue
            y=tuple(7+9*x for x in b)
            n=realize(y); assert not pal(n)
            rows=[y];pals=[];g=[]
            for _ in range(6):
                m=step(n);g.append(len(str(m))-len(str(n)));n=m
                rows.append(raw(n));pals.append(pal(n));clocks+=1
            contacts=[p+1 for p in range(1,L-2) if b[p-1:p+3]==(0,1,1,0)]
            assert g[:5]==[0,1,0,1,0]
            assert not any(pals[:4]); assert pals[4]==(not contacts)
            assert [i for i,x in enumerate(rows[3]) if x==18]==contacts
            assert [i for i,x in enumerate(rows[4]) if x>=10]==[j for p in contacts for j in [p,p+1]]
            assert all(rows[4][j]==10 for p in contacts for j in [p,p+1])
            assert rows[5][0]==4
            assert rows[6][0]==(9 if b[2] else 8)
            f=inverse_f(y);h=inverse_g(y)
            if L%2==0:assert (f is not None)==(b.count(0)%4==0)
            for inv in (f,h):
                if inv is not None:assert raw(step(realize(inv)))==y
            root_only+=int(f is None and h is None)
            contacts_count+=len(contacts);cases+=1
    print(f'PASS {cases} canonical symmetric rows, {clocks} original integer clocks, {contacts_count} length-two contacts, {root_only} predecessor-excluded rows (paper classification).')

if __name__=='__main__':check()
