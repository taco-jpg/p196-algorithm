from collections import deque
from itertools import product
p=4
def decode(n):
    q=[]
    for _ in range(p):q.append(n%19);n//=19
    return tuple(q[::-1])
def ports(w,g):
    def run(x,ww):
        u=[]
        for q in ww:u.append((q+x)%10);x=(q+x)//10
        return x,u
    l,u=next((x,run(x,w)[1]) for x in (0,1) if run(x,w)[0]==x)
    h,vr=next((x,run(x,w[::-1])[1]) for x in (0,1) if run(x,w[::-1])[0]==x)
    v=vr[::-1];return (l,h,v[-1] if g else 0),tuple(u[i]+v[(i-g)%p] for i in range(p))
def edges(s,g):
    l,h,v=s
    for q,H in product(range(19),(0,1)):
        if (q+H)//10!=h:continue
        u=(q+l)%10;b=(q+H)%10
        yield q,((q+l)//10,H,b if g else 0),u+(v if g else b)
def path(start,end,g,y=None,prefix=False):
    start=(0,start,not prefix);todo=deque([start]);seen={start:()}
    while todo:
        i,s,used=todo.popleft();qs=seen[i,s,used]
        if i==0 and s==end and used:return qs
        for q,t,o in edges(s,g):
            if not used and q==0:continue
            if y is not None and o!=y[i]:continue
            z=((i+1)%p,t,True)
            if z not in seen:seen[z]=qs+(q,);todo.append(z)
    return None
def trace(q,s,t,g):
    l,h,v=s;L,H,V=t;u=[];b=[]
    for x in q:u.append((x+l)%10);l=(x+l)//10
    assert l==L
    for x in reversed(q):b.append((x+H)%10);H=(x+H)//10
    b.reverse();assert H==h and (not g or (b[-1] if b else v)==V)
    return tuple(a+c for a,c in zip(u,([v]+b[:-1]) if g else b))
def rep(q,c):
    h=[min(9,x) for x in q];l=[x-y for x,y in zip(q,h)]
    return ''.join(map(str,h+([] if c==10 else [c])+l[::-1]))
def fold(s):return tuple(int(s[i])+int(s[-1-i]) for i in range(len(s)//2)),int(s[len(s)//2]) if len(s)%2 else 10
count=0;physical=0;families=[]
for line in open('merge4.log'):
    if not line.startswith(' OLD'):continue
    a,b,g,z=map(int,line.split()[1:]);w=decode(a//11);B=decode(b);c=a%11
    s,y=ports(B,g);t,Y=ports(w,g);assert y==Y
    D=path(s,t,g,y)
    A=path((0,g,g),s,g,prefix=True)
    if D is None or A is None:continue
    count+=1
    P=trace(A,(0,g,g),s,g);assert trace(B,s,s,g)==y and trace(w,t,t,g)==y
    assert trace(D,s,t,g)==y*(len(D)//p)
    l,h,v=t;mid=10 if c==10 else (2*c+l)%10
    assert h==(l if c==10 else (2*c+l)//10)
    extra=();C=mid
    if g:
        if c==10:C=v
        else:extra=(mid+v,);C=10
    assert C==z%11
    for k,m in product(range(1,11),repeat=2):
        q=A+B*k+D+w*m;n=rep(q,c);res=str(int(n)+int(n[::-1]));Q=P+y*(k+m+len(D)//p)+extra
        assert fold(res)==(Q,C) and len(res)==len(n)+g
        assert n!=n[::-1] and res!=res[::-1]
        physical+=1
    families.append((a,b,g,z,A,B,D,w,P,y,extra,C))
print('physically attached old merger edges',count,'direct integer checks',physical)
for row in families:print(row)
