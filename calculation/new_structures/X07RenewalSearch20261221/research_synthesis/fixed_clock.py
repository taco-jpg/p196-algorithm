"""Exact linked-parameter renewal synthesis with a prescribed true growth word."""
import z3 as Z
import argparse,json,time

def synth(a,b,p,growth,sizes,timeout,base=10,pins=None):
    assert sum(growth)==2*p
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
        h=len(x);k=len(xp)
        # Sum x == 1 mod 9; range of sum fits chosen width.
        sw=max(5,((base-1)*len(xp)).bit_length()+1)
        def addmod(word):
            total=sum([Z.ZeroExt(sw-4,d) for d in word],Z.BitVecVal(0,sw))
            so.add(Z.URem(total,base-1)==(1%(base-1)))
        addmod(x);addmod(xp)
        ls=[2*h]
        for g in growth:ls.append(ls[-1]+g)
        ds=[[Z.BitVec('d_%d_%d_%d'%(sz,t,i),4) for i in range(ll)] for t,ll in enumerate(ls)]
        first=list(reversed(x+[base-1-d for d in x]));last=list(reversed(xp+[base-1-d for d in xp]))
        for lhs,rhs in zip(ds[0],first):so.add(lhs==rhs)
        for lhs,rhs in zip(ds[-1],last):so.add(lhs==rhs)
        for t,(row,ll) in enumerate(zip(ds,ls)):
            for d in row:so.add(Z.ULE(d,base-1))
            so.add(row[-1]!=0)
            so.add(Z.Or([row[i]!=row[ll-1-i] for i in range(ll//2)]))
        for t,g in enumerate(growth):
            row=ds[t];nxt=ds[t+1];ll=len(row)
            cs=[Z.BitVec('c_%d_%d_%d'%(sz,t,i),1) for i in range(ll+1)]
            so.add(cs[0]==0,cs[-1]==g)
            if g:so.add(nxt[-1]==1)
            for i in range(ll):
                so.add(Z.ZeroExt(1,row[i])+Z.ZeroExt(1,row[ll-1-i])+Z.ZeroExt(4,cs[i])
                       ==Z.ZeroExt(1,nxt[i])+base*Z.ZeroExt(4,cs[i+1]))
        rec.append((sz,ds))
    start=time.time();status=so.check();dt=time.time()-start
    res={'base':base,'a':a,'b':b,'p':p,'growth':''.join(map(str,growth)),'sizes':sizes,'status':str(status),'seconds':dt}
    if status==Z.unknown:res['reason']=so.reason_unknown()
    if status==Z.sat:
        m=so.model();ev=lambda x:m.eval(x).as_long()
        res.update(A=''.join(map(str,map(ev,A))),U=''.join(map(str,map(ev,U))),B=''.join(map(str,map(ev,B))))
        res['orbits']=[]
        for sz,ds in rec:
            ns=[''.join(str(ev(d)) for d in reversed(row)) for row in ds]
            assert all(int(y,base)==int(x,base)+int(x[::-1],base) for x,y in zip(ns,ns[1:]))
            assert all(x!=x[::-1] for x in ns)
            res['orbits'].append({'m':sz,'numbers':ns})
    return res

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--a',type=int,default=5);ap.add_argument('--b',type=int,default=5)
    ap.add_argument('--p',type=int,default=7);ap.add_argument('--growth',default='10'*14)
    ap.add_argument('--sizes',default='1,2');ap.add_argument('--seconds',type=int,default=120)
    ar=ap.parse_args()
    print(json.dumps(synth(ar.a,ar.b,ar.p,list(map(int,ar.growth)),list(map(int,ar.sizes.split(','))),ar.seconds*1000)),flush=True)
