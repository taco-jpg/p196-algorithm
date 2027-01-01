from collections import Counter

def graph(k):
    P=10**k; M=P-1; D=M*P*P
    R=[int(str(i).zfill(k)[::-1]) for i in range(P)]
    def R2(x):return int(str(x).zfill(2*k)[::-1])
    states={}; edges={}; data={}
    for z in range(1,M):
        r=R[z]
        for s in range(k):
            rho=(r*10**s)%M; a=R[rho]; L=rho*(P+1)
            etas=[M*(R2(L+eps)-R2(L)) for eps in (-1,0,1,2)]
            for delta in (0,1):
                c=z-delta*M; h=R[z]-R[z+delta]
                gamma=r*P*P-h*M*P
                for eps,eta in zip((-1,0,1,2),etas):
                    A=a*P*P+eta
                    if not (D<=10*A<=10*D):continue
                    if (10*A==D and c>0) or (A==D and c<=0):continue
                    e=rho-eps*M; cp=c+e
                    if not (-M<cp<M) or not cp:continue
                    B=A+gamma
                    if not (D<=10*B<=20*D):continue
                    g=int(B>D or (B==D and cp<=0))
                    if gamma<0 or gamma>D:continue
                    if g and B%10:continue
                    key=(z,delta,s,eps); Ap=B//(10**g)
                    zp=cp%M; dp=int(cp<0); sp=(s+g)%k
                    states[z,delta,s,A]=key
                    data[key]=(A,gamma,c,e,g)
                    edges[key]=(zp,dp,sp,Ap)
    E={x:states[y] for x,y in edges.items() if y in states}
    seen=set(); cycles=[]
    for x in E:
        if x in seen:continue
        path=[]; pos={}
        while x in E and x not in seen and x not in pos:
            pos[x]=len(path);path.append(x);x=E[x]
        if x in pos:cycles.append(path[pos[x]:])
        seen.update(path)
    hist=Counter((len(c),sum(data[x][-1] for x in c),sum(data[x][0]==data[x][1] and data[x][2]==data[x][3] for x in c)) for c in cycles)
    print(k,'states',len(data),'edges',len(E),'cycles',len(cycles),'cycle histogram',hist,flush=True)
    for cy in cycles:
        if sum(data[x][-1] for x in cy)>0 and not any(data[x][0]==data[x][1] and data[x][2]==data[x][3] for x in cy):print('CANDIDATE',cy,flush=True)
    return data,E,cycles

def replay(k):
    data,E,cycles=graph(k)
    P=10**k; M=P-1; D=M*P*P
    def R(n):return int(str(n)[::-1])
    for x,(A,gamma,c,e,g) in data.items():
        z,delta,s,eps=x
        w=4*k+3+((s-(4*k+3))%k); W=10**w
        def exact(num):
            assert num%D==0
            return num//D
        Y=exact(A*W-c*P*P); N=exact(A*P*W-c*P*P)
        assert len(str(Y))==w and len(str(N))==w+k
        assert N==P*Y+c
        assert R(Y)==exact(gamma*W-e*P*P)
        assert R(N)==exact(gamma*P*W-e*P*P)
        Yp=Y+R(Y); Np=N+R(N)
        assert Np==P*Yp+c+e
        assert len(str(Yp))==w+g and len(str(Np))==w+k+g
        if x in E:
            y=E[x]; Ap,gp,cp,ep,gg=data[y]; Wp=W*10**g
            assert Yp==exact(Ap*Wp-cp*P*P)
            assert Np==exact(Ap*P*Wp-cp*P*P)
    print('PASS actual whole-integer replay',k,len(data),len(E),flush=True)
    return len(data),len(E),len(cycles)

if __name__=='__main__':
    expected=[(30,7,0),(660,162,0),(10608,2405,0),(141504,31826,0)]
    for k,want in enumerate(expected,1):assert replay(k)==want
