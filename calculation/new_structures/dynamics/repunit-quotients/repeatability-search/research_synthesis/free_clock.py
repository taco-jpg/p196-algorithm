"""Exact synthesis; variable decimal lengths are encoded as bit-vectors."""
import z3 as Z
import argparse,json,time

def synth(a,b,p,steps,sizes,timeout,base=10,pins=None):
    so=Z.SolverFor('QF_BV');so.set(timeout=timeout)
    vs=[Z.BitVec('v%d'%i,4) for i in range(a+p+b)]
    A,U,B=vs[:a],vs[a:a+p],vs[a+p:]
    for d in vs:so.add(Z.ULE(d,base-1))
    so.add(A[0]!=0)
    if pins:
        for nm,block in [('A',A),('U',U),('B',B)]:
            for d,c in zip(block,pins[nm]):so.add(d==int(c))
    for q in range(1,p):
        if p%q==0:so.add(Z.Or([U[i]!=U[i%q] for i in range(p)]))
    rec=[]
    for sz in sizes:
        x=A+U*sz+B;xp=A+U*(sz+1)+B
        h=len(x);k=len(xp);D=2*k;nb=(D+2).bit_length()
        sw=max(5,((base-1)*len(xp)).bit_length()+1)
        for word in (x,xp):
            total=sum([Z.ZeroExt(sw-4,d) for d in word],Z.BitVecVal(0,sw))
            so.add(Z.URem(total,base-1)==(1%(base-1)))
        ns=[Z.BitVec('n_%d_%d'%(sz,t),nb) for t in range(steps+1)]
        ds=[[Z.BitVec('d_%d_%d_%d'%(sz,t,i),4) for i in range(D)] for t in range(steps+1)]
        so.add(ns[0]==2*h,ns[-1]==D,ns[1]==2*h+1)
        first=list(reversed(x+[base-1-d for d in x]));last=list(reversed(xp+[base-1-d for d in xp]))
        for i in range(D):
            so.add(ds[0][i]==(first[i] if i<len(first) else 0),ds[-1][i]==last[i])
        for t,row in enumerate(ds):
            so.add(Z.UGE(ns[t],2*h),Z.ULE(ns[t],min(D,2*h+t)))
            for i,d in enumerate(row):
                so.add(Z.ULE(d,base-1),Z.Implies(Z.ULE(ns[t],i),d==0),Z.Implies(ns[t]==i+1,d!=0))
            for ell in range(2*h,min(D,2*h+t)+1):
                so.add(Z.Implies(ns[t]==ell,Z.Or([row[i]!=row[ell-1-i] for i in range(ell//2)])))
        for t in range(steps):
            row=ds[t];nxt=ds[t+1]
            so.add(Z.Or(ns[t+1]==ns[t],ns[t+1]==ns[t]+1))
            cs=[Z.BitVec('c_%d_%d_%d'%(sz,t,i),1) for i in range(D+1)]
            so.add(cs[0]==0,cs[-1]==0)
            for i in range(D):
                rev=Z.BitVecVal(0,4)
                for ell in range(max(2*h,i+1),min(D,2*h+t)+1):
                    rev=Z.If(ns[t]==ell,row[ell-1-i],rev)
                so.add(Z.ZeroExt(1,row[i])+Z.ZeroExt(1,rev)+Z.ZeroExt(4,cs[i])
                       ==Z.ZeroExt(1,nxt[i])+base*Z.ZeroExt(4,cs[i+1]))
        rec.append((sz,ds,ns))
    start=time.time();status=so.check();dt=time.time()-start
    res={'base':base,'a':a,'b':b,'p':p,'steps':steps,'sizes':sizes,'status':str(status),'seconds':dt}
    if status==Z.unknown:res['reason']=so.reason_unknown()
    if status==Z.sat:
        m=so.model();ev=lambda x:m.eval(x).as_long()
        res.update(A=''.join(map(str,map(ev,A))),U=''.join(map(str,map(ev,U))),B=''.join(map(str,map(ev,B))))
        res['orbits']=[]
        for sz,ds,ls in rec:
            ns=[''.join(str(ev(d)) for d in reversed(row[:ev(ll)])) for row,ll in zip(ds,ls)]
            assert all(int(y,base)==int(x,base)+int(x[::-1],base) for x,y in zip(ns,ns[1:]))
            assert all(x!=x[::-1] for x in ns)
            res['orbits'].append({'m':sz,'numbers':ns,'growth':''.join(str(ev(b)-ev(a)) for a,b in zip(ls,ls[1:]))})
    return res

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--a',type=int,default=3);ap.add_argument('--b',type=int,default=3)
    ap.add_argument('--p',type=int,default=3);ap.add_argument('--steps',type=int,default=24)
    ap.add_argument('--sizes',default='1,2');ap.add_argument('--seconds',type=int,default=120)
    ar=ap.parse_args()
    print(json.dumps(synth(ar.a,ar.b,ar.p,ar.steps,list(map(int,ar.sizes.split(','))),ar.seconds*1000)),flush=True)
