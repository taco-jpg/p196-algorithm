"""Independent original-integer variable-height replay."""
from pathlib import Path
exec((Path(__file__).parent/'verify.py').read_text().split('checks=0; examples=[]')[0])

def height_tape(L,p,k):
    q=L-2-p; m=abs(p-q)
    if p==q: return [0]*p+[k,k]+[0]*p
    if p<q:
        if k==9:
            v=[-1,20,-1] if m==1 else [-1,10]+[0]*(m-2)+[10,-1]
            return [0]*p+v+[0]*p
        return [k*x for x in plateau(L,p)]
    if k==8:
        v=[10,-13,10] if m==1 else [10,-11]+[-9]*(m-2)+[-11,10]
        return [0]*q+v+[0]*q
    if k==9:
        v=[10,-2,10] if m==1 else [10,-1]+[0]*(m-2)+[-1,10]
        return [0]*q+v+[0]*q
    if k==7 and m==1:return [0]*q+[10,-24,10]+[0]*q
    return [k*x for x in plateau(L,p)]

def valid(r):
    return all(-18<=x<=18 for x in r) and (len(r)%2==0 or r[len(r)//2]%2==0)

def expected(L,p,k):
    q=L-2-p;m=abs(p-q)
    if p==q:return True
    if p<q:return (k==1 and L%2==0) or k==2 or (k==9 and m>=2)
    return (k in (1,8) and L%2==0) or k==9

def realize_diff(r):
    L=len(r)
    rn=[max(0,-x) for x in r];rc=[max(0,x) for x in r]
    for j in (0,L-1):rn[j]+=1;rc[j]+=1
    return numeral(rc),numeral(rn)

ncheck=0
for L in range(2,81):
    for p in range(L-1):
        for k in range(1,10):
            r=height_tape(L,p,k)
            assert len(r)==L and r==r[::-1] and eval10(r)==11*k*10**p
            assert max(map(abs,r))<=72
            assert valid(r)==expected(L,p,k)
            if valid(r):
                C,N=realize_diff(r)
                assert step(C)-step(N)==11*k*10**p
                ncheck+=1
print('realized variable-height numerical pairs:',ncheck)

def branch99(L,p,g,positive):
    q=L-2-p;lo=min(p,q);hi=max(p,q)
    assert lo>=4 and hi-lo>=3 and hi<=L-6
    r=height_tape(L,p,9)
    B=[2]*L
    for i,v in [(0,18 if g else 3),(1,8 if g else 10),(2,9 if g else 8)]:
        B[i]=B[L-1-i]=v
    for i,v in enumerate(r):
        if v==-1:B[i]=10 if positive else 9
        if v==10:B[i]=8
    N=numeral(B); C=numeral([x+y for x,y in zip(B,r)])
    M,A=step(N),step(C)
    assert len(str(A))==len(str(M))==L+g
    assert all(x!=rev(x) for x in (C,N,A,M))
    delta=[a-b for a,b in zip(tape(A),tape(M))]
    exp=[0]*(L+g);exp[p:p+3]=[9,-1,1] if positive else [-1,0,1]
    assert delta==exp
    assert A-M==99*10**p
    assert step(A)-step(M)==99*(10**p+(9 if positive else -1)*10**(L+g-3-p))
    return C,N,A,M

n=0
for L in range(12,61):
 for p in range(3,L-4):
  q=L-2-p
  if min(p,q)<4 or abs(p-q)<3:continue
  for g in (0,1):
   for pos in (False,True):
    C,N,A,M=branch99(L,p,g,pos);n+=1
    if L==16 and p==4:print('signed example',L,p,g,pos,C,N,A,M)
print('signed local numeric-99 branches:',n)

def centered_eraser(p):
 L=2*p+2
 B=[2]*L
 for i,v in [(0,18),(1,8),(2,9)]:B[i]=B[L-1-i]=v
 B[p]=B[p+1]=1
 N=numeral(B);rc=B.copy();rc[p]+=9;rc[p+1]+=9;C=numeral(rc)
 A,M=step(C),step(N)
 assert len(str(A))==len(str(M))==L+1
 assert all(x!=rev(x) for x in (C,N,A,M))
 d=[a-b for a,b in zip(tape(A),tape(M))]; exp=[0]*(L+1);exp[p:p+3]=[-1,0,1]
 assert d==exp and A-M==99*10**p
 assert step(A)==step(M) and step(A)!=rev(step(A)) and len(str(step(A)))==L+2
 return C,N,A,M,step(A)
for p in range(4,100):
 x=centered_eraser(p)
 if p==4:print('centered G eraser example',*x)
print('centered G eraser controls: 96')
