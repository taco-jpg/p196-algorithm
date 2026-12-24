import argparse,json,time
import z3

def build(T,p,s,w,r,d,refs=(0,),timeout=10000,allow_guard=False,pair_return=False,clock=None):
    S=z3.SolverFor('QF_BV');S.set(timeout=timeout)
    pre=[z3.BitVec(f'P{i}',5) for i in range(p)]
    post=[z3.BitVec(f'S{i}',5) for i in range(s)]
    block=[z3.BitVec(f'W{i}',5) for i in range(w)]
    for v in pre+post+block:S.add(z3.ULE(v,9))
    assert d%w==0
    kb=(2*d+1).bit_length()
    kk=[z3.BitVec(f'k{t}',kb) for t in range(T+1)]
    S.add(kk[0]==0,kk[-1]==2*d)
    if not allow_guard:S.add(kk[1]==1)
    for t in range(T):S.add(z3.Or(kk[t+1]==kk[t],kk[t+1]==kk[t]+1))
    for t in range(T+1):S.add(z3.ULE(kk[t],2*d))
    if clock is not None:
        assert len(clock)==T and sum(map(int,clock))==2*d
        k=0;known_ks=[0]
        for t,v in enumerate(clock):
            k+=int(v);S.add(kk[t+1]==k);known_ks.append(k)
    for rr in refs:
        repeats=r+rr
        b=pre+block*repeats+post
        bt=pre+block*(repeats+d//w)+post
        h=len(b);n=2*h;N=n+2*d
        sz=(len(bt)*9+1).bit_length()
        S.add(z3.UGE(b[0],1),z3.UGE(bt[0],1))
        if not pair_return:
            S.add(z3.URem(z3.Sum([z3.ZeroExt(sz-5,v) for v in b]),9)==1)
            S.add(z3.URem(z3.Sum([z3.ZeroExt(sz-5,v) for v in bt]),9)==1)
        start=[9-v for v in reversed(b)]+list(reversed(b))
        end=[9-v for v in reversed(bt)]+list(reversed(bt))
        ds=[[z3.BitVec(f'd{rr}_{t}_{i}',5) for i in range(N)] for t in range(T+1)]
        for i in range(N):
            if pair_return:
                if i<n:S.add(ds[0][i]+ds[0][n-1-i]==start[i]+start[n-1-i])
                else:S.add(ds[0][i]==0)
            else:S.add(ds[0][i]==(start[i] if i<n else 0))
            if pair_return:S.add(ds[T][i]+ds[T][N-1-i]==end[i]+end[N-1-i])
            else:S.add(ds[T][i]==end[i])
        if pair_return:
            S.add(z3.Or([ds[T][i]!=ds[T][N-1-i] for i in range(N//2)]))
        for t in range(T+1):
            for i in range(N):S.add(z3.ULE(ds[t][i],9))
            for k in ([known_ks[t]] if clock is not None else range(2*d+1)):
                S.add(z3.Implies(kk[t]==k,z3.And(z3.UGE(ds[t][n+k-1],1),*[ds[t][i]==0 for i in range(n+k,N)])))
        for t in range(T):
            cs=[z3.Bool(f'c{rr}_{t}_{i}') for i in range(N+1)]
            S.add(z3.Not(cs[0]),z3.Not(cs[-1]))
            for i in range(N):
                if clock is not None:
                    j=n+known_ks[t]-1-i
                    rev=ds[t][j] if j>=0 else z3.BitVecVal(0,5)
                else:rev=z3.Sum([z3.If(kk[t]==k,ds[t][n+k-1-i],z3.BitVecVal(0,5)) for k in range(max(0,i-n+1),2*d+1)])
                S.add(ds[t][i]+rev+z3.If(cs[i],z3.BitVecVal(1,5),z3.BitVecVal(0,5))==ds[t+1][i]+z3.If(cs[i+1],z3.BitVecVal(10,5),z3.BitVecVal(0,5)))
            S.add(z3.Or([z3.And(kk[t]==k,z3.Or([ds[t][i]!=ds[t][n+k-1-i] for i in range((n+k)//2)])) for k in ([known_ks[t]] if clock is not None else range(2*d+1))]))
    return S,(pre,block,post,kk)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--T',type=int,default=12);ap.add_argument('--p',type=int,default=3);ap.add_argument('--s',type=int,default=3);ap.add_argument('--w',type=int,default=1);ap.add_argument('--r',type=int,default=4);ap.add_argument('--d',type=int,default=1);ap.add_argument('--timeout',type=int,default=20000);ap.add_argument('--refs',default='0,1');ap.add_argument('--allow-guard',action='store_true');ap.add_argument('--pair-return',action='store_true');ap.add_argument('--clock')
    a=ap.parse_args();t=time.time()
    solver,v=build(a.T,a.p,a.s,a.w,a.r,a.d,tuple(map(int,a.refs.split(','))),a.timeout,a.allow_guard,a.pair_return,a.clock)
    ans=solver.check();out={'args':vars(a),'status':str(ans),'seconds':time.time()-t}
    if ans==z3.sat:
        m=solver.model();out['values']=[[m.eval(x).as_long() for x in row] for row in v]
    elif ans==z3.unknown:out['reason']=solver.reason_unknown()
    print(json.dumps(out),flush=True)
