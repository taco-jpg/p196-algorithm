# Exact block certificate; Python uses the unchanged integer operation.
from itertools import product
def trace(block, start, finish, output):
    l,h,vprev=start; L,H,V=finish
    u=[];v=[];x=l
    for q in block:
        t=q+x;u.append(t%10);x=t//10
    assert x==L
    x=H
    for q in reversed(block):
        t=q+x;v.append(t%10);x=t//10
    v.reverse();assert x==h and v[-1]==V
    assert tuple(a+b for a,b in zip(u,[vprev]+v[:-1]))==output
DATA=[
 (4,10,1,(1,17,17,1),(2,9,16,9),
  [((10,10,0,0,0),(0,1,1),(0,0,0),(1,2,1,0,0)),
   ((8,1,1,8),(0,0,0),(0,0,8),(8,9,2,9)),
   ((8,1,1,8),(0,0,8),(0,0,8),(16,9,2,9)),
   ((8,10),(0,0,8),(1,0,0),(16,9)),
   ((1,17,17,1),(1,0,0),(0,0,1),(2,9,16,9)),
   ((1,17,17,1),(0,0,1),(0,0,1),(2,9,16,9))],(1,2,1,0,0,8,9)),
 (5,0,10,(0,2,3,3,2),(2,5,6,5,2),
  [((9,15,6,0,0),(0,1,1),(0,0,0),(10,5,12,6,0)),
   ((3,2,0,2,3),(0,0,0),(0,0,3),(3,5,2,2,5)),
   ((3,2,0,2,3),(0,0,3),(0,0,3),(6,5,2,2,5)),
   ((3,11),(0,0,3),(1,0,1),(6,5)),
   ((0,2,3,3,2),(1,0,1),(0,0,2),(2,2,5,6,5)),
   ((0,2,3,3,2),(0,0,2),(0,0,2),(2,2,5,6,5))],(10,5,12,6,0,3,5,2))]
def cap(q,w):
    return next((i+1 for i in range(len(q)-1,-1,-1) if q[i]!=w[(i-len(q))%len(w)]),0)
def rep(q,c):
    hi=[min(9,x) for x in q];lo=[x-y for x,y in zip(q,hi)]
    return ''.join(map(str,hi+([] if c==10 else [c])+lo[::-1]))
def fold(s):
    return tuple(int(s[i])+int(s[-1-i]) for i in range(len(s)//2)),int(s[len(s)//2]) if len(s)%2 else 10
def run():
    count=0
    for p,c,C,w,W,rows,P in DATA:
        A,B,Br,D,X,Xr=rows
        for r in rows:trace(*r)
        assert A[1]==(0,1,1) and A[2]==B[1] and B[2]==Br[1]==Br[2]==D[1]
        assert D[2]==X[1] and X[2]==Xr[1]==Xr[2]
        l,h,v=Xr[2]
        assert h==(l if c==10 else (2*c+l)//10)
        extra=() if c==10 else ((2*c+l)%10+v,)
        assert C==(v if c==10 else 10)
        base=A[3]+B[3]+D[3]+X[3]+extra
        assert base==P+W*2
        for block,offset in ((Br[3],len(A[3])+len(B[3])),(Xr[3],len(A[3])+len(B[3])+len(D[3])+len(X[3]))):
            assert block==tuple(W[(offset-len(P)+j)%p] for j in range(p))
        assert A[0][0]%10!=1
        assert cap(P+W,W)==6
        assert D[0][-1]!=w[-1]
        for k,m in product(range(1,41),repeat=2):
            q=A[0]+B[0]*k+D[0]+w*m
            Q=P+W*(k+m)
            n=rep(q,c);t=str(int(n)+int(n[::-1]))
            assert fold(t)==(Q,C) and len(t)==len(n)+1
            assert n!=n[::-1] and t!=t[::-1]
            assert cap(q,w)==7+p*k and cap(Q,W)==6
            count+=1
        print('period',p,'12? block checks',len(rows),'input cap 7+p*k; output cap 6; tests',1600)
    print('direct integer tests',count)
if __name__=='__main__':run()
