"""Exact local physical gap erosion. Paper proof, not Lean or existence."""
from itertools import product
from random import Random
K=(8,16,14,10,2,4)
A=((6,7),(14,15),(9,10,11,12),(4,5,6,7,8),(1,),(3,))
SHRINK=(1,0,1,2,1,0)

def step(q):
    # Realize actual digits with exact q and true center. No artificial width.
    w=len(q); assert q==q[::-1] and (w%2==0 or q[w//2]%2==0)
    ds=[0]*w
    for i in range(w//2):
        ds[i]=max(0,q[i]-9); ds[-1-i]=min(9,q[i])
    if w%2: ds[w//2]=q[w//2]//2
    assert ds[-1]>0
    n=int(''.join(map(str,ds[::-1])))
    z=n+int(str(n)[::-1]); ys=list(map(int,str(z)[::-1]))
    return [a+b for a,b in zip(ys,ys[::-1])],len(ys)-w

def edge(t,x,p):
    k=K[t]; b=int(k>9);d=k-9*b
    u=int(x+p>=10);v=int(x+b>=10)
    if t%2==0:
        return k+x+u+b-10*(b+v),1
    if u!=b:
        return 2*d+u-b,1
    return 2*x+p+b-10*(u+v),0

def check():
    table=0
    for t in range(6):
        for x,p in product(A[t],(0,1)):
            y,advance=edge(t,x,p)
            assert y in A[(t+1)%6]
            assert advance==int(t in (0,2,3,4));table+=1
    rng=Random(196)
    cases=0
    for t in range(6):
        for x,y,g,p,s in product(A[t],A[t],range(1,15),(0,1),(0,1)):
            q=[rng.randrange(19) for _ in range(40)]
            q[0]=17 if t%2==0 else 8
            a=8; j=a+g+1
            q[a-1]=10 if p else 8
            q[a]=x;q[a+1:j]=[K[t]]*g;q[j]=y
            q[j+1]=10 if s else 8
            q+=q[::-1]
            qq,gr=step(q);assert gr==int(t%2==0)
            ar=a+int(t in (0,2,3,4)); jr=j-int(t==3)
            if ar<jr:
                assert qq[ar+1:jr]==[K[(t+1)%6]]*(jr-ar-1)
                assert qq[ar] in A[(t+1)%6] and qq[jr] in A[(t+1)%6]
                assert jr-ar-1==max(0,g-SHRINK[t])
            else:
                assert t==3 and g==1 and qq[a+1]==0
            cases+=1
    print('PASS',table,'edge rows;',cases,'literal decimal gap checks')
    count=0; clocks=0; exits=0
    for g,l,r in product(range(1,41),(1,3,9),(1,4,8)):
        guard=2*g+60
        a=guard+l-1; j=a+g+1
        q=[17]+[8]*(guard-1)+[7]*l+[8]*g+[7]*r+[8]*guard
        q+=q[::-1]
        for i in range(6*((g+4)//5)):
            t=i%6; qq,gr=step(q)
            if gr!=int(t%2==0):exits+=1;break
            a+=int(t in (0,2,3,4)); j-=int(t==3)
            q=qq; clocks+=1
            if j-a<=1:break
            assert q[a+1:j]==[K[(t+1)%6]]*(j-a-1)
            assert q[a] in A[(t+1)%6] and q[j] in A[(t+1)%6]
        else:raise AssertionError('gap did not close')
        if j-a<=1: count+=1
    print('PASS',count,'multi-clock physical contacts;',clocks,'actual clocks;',exits,'calendar exits (not forced)')

# Known physical head prefix. Each reverse scan is reset by the last non-9.
def prefix(q):
    j=max(i for i,x in enumerate(q) if x!=9)
    q=q[:j+1]
    u=[];c=0
    for x in q:c=int(x+c>=10);u.append(c)
    v=[0]*len(q);c=0
    for i in range(j,-1,-1):c=int(q[i]+c>=10);v[i]=c
    g=v[0]
    if g:
        out=[q[0]-10*u[0]+1]+[q[i]+q[i-1]+u[i-1]+v[i]-10*(u[i]+v[i-1]) for i in range(1,j+1)]
    else:
        out=[2*q[i]+(u[i-1] if i else 0)+v[i+1]-10*(u[i]+v[i]) for i in range(j)]
    assert all(0<=x<=18 for x in out)
    return out,g

def head_certificate():
    q=[17]+[8]*26;heads=[];growths=[]
    for t in range(46):
        heads.append(q[0]); qq,g=prefix(q);growths.append(g)
        assert g==((t%2==0) if t<44 else t==45)
        assert (q[0]!=11 if g else max(q)>=10)
        q=qq
    assert heads[44:]==[6,13] and q[0]==4
    print('PASS exact head certificate:',heads,'then',q,'calendar',''.join('G' if g else 'F' for g in growths))
    return growths

# Known finite window, independently reset both physical carry scans. Indices
# are actual LSD positions relative to the initial edge, not moving padding.
def window(lo,q,g):
    i=next(i for i,x in enumerate(q) if x!=9)
    j=max(i for i,x in enumerate(q) if x!=9)
    q=q[i:j+1];lo+=i
    u=[];c=0
    for x in q:c=int(x+c>=10);u.append(c)
    v=[0]*len(q);c=0
    for i in range(len(q)-1,-1,-1):c=int(q[i]+c>=10);v[i]=c
    if g:
        out=[q[i]+q[i-1]+u[i-1]+v[i]-10*(u[i]+v[i-1]) for i in range(1,len(q))]
    else:
        out=[2*q[i]+u[i-1]+v[i+1]-10*(u[i]+v[i]) for i in range(1,len(q)-1)]
    assert all(0<=x<=18 for x in out)
    return lo+1,out

def slip_certificate():
    calendar=head_certificate();lo=-100;q=[7]*101+[8]*100
    rows=[]
    for t,g in enumerate(calendar):
        if t>=42:
            r=max(lo+i for i,x in enumerate(q) if x!=K[t%6]);rows.append((t,lo,lo+len(q)-1,r,q[r-lo-5:r-lo+5]))
        lo,q=window(lo,q,g)
    r=max(lo+i for i,x in enumerate(q) if x!=2);rows.append((46,lo,lo+len(q)-1,r,q[r-lo-5:r-lo+5]))
    assert [row[3] for row in rows]==[28,29,29,29,29]
    assert rows[2][-1][4:7]==[7,10,14]
    assert rows[3][-1][4:7]==[16,1,10]
    assert rows[4][-1][4:7]==[12,8,2]
    print('PASS exact arbitrary-length window certificate:',rows)
    cases=0;clocks=0
    for l,r,gap in product((101,129,207),(101,143,211),(100,137,225)):
        start=130; a=start+l-1;j=a+gap+1
        q=[17]+[8]*(start-1)+[7]*l+[8]*gap+[7]*r+[8]*130;q+=q[::-1]
        ar=a;jr=j
        for t,g in enumerate(calendar):
            qq,gr=step(q);assert gr==g;clocks+=1
            if t<44:
                ar+=int(t%6 in (0,2,3,4));jr-=int(t%6==3)
            elif t==45:jr+=1
            assert qq[ar+1:jr]==[K[(t+1)%6]]*(jr-ar-1)
            assert qq[ar]!=K[(t+1)%6] and qq[jr]!=K[(t+1)%6]
            if t==43:assert jr-ar-1==gap-36
            if t==45:assert jr-ar-1==gap-35
            q=qq
        cases+=1
    print('PASS',cases,'actual long-run phase-slip examples;',clocks,'actual clocks')

if __name__=='__main__':
    check()
    slip_certificate()
