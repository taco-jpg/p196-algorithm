"""Exact bounded bridge synthesis from symmetric X07 difference words."""
import argparse
import json
import time
import z3


def solve(h,T,jump,timeout=30000,core=False,seed=31):
    start=time.monotonic()
    n0=2*h
    W=n0+T+1
    s=z3.SolverFor('QF_BV');s.set(timeout=timeout,random_seed=seed)
    B=lambda x,n=5:z3.BitVecVal(x,n)
    p=[z3.BitVec(f'p{i}',5) for i in range(h)]
    for x in p:s.add(z3.ULE(x,B(18)))
    for i in range(h):s.add(p[i]+p[h-1-i]==B(18))
    s.add(p[0]==B(9),z3.UGT(p[1],B(9)))
    # Eight units of total symmetric gauge freedom suffice for any residue.
    # This avoids fixing a special central difference in the positive search.
    caps=[z3.If(z3.UGE(p[i],B(9)),B(18)-p[i],p[i]) for i in range(h//2)]
    if h%2==0:
        csum=sum((z3.ZeroExt(7,x) for x in caps),B(0,12))
        s.add(z3.UGE(csum,B(8,12)))
    if core:
        data=json.load(open('../prefix_core.json'))
        # Canonical nested trie avoids a large flat disjunction.
        trie={}
        for r in data['survivors']:
            if isinstance(r,int):
                v=r;rs=[]
                for i in range(4):rs.append(v%19-9);v//=19
                r=tuple(reversed(rs))
            if r[0]!=0 or r[1]<=0:continue
            at=trie
            for a in r:at=at.setdefault(a,{})
        tree_cache={}
        def oneof(i,vs):
            vs=sorted(v+9 for v in vs)
            if len(vs)==19:return z3.BoolVal(True)
            runs=[];a=b=vs[0]
            for v in vs[1:]:
                if v==b+1:b=v
                else:runs.append((a,b));a=b=v
            runs.append((a,b))
            return z3.Or(*[p[i]==B(a) if a==b else
                          z3.And(z3.UGE(p[i],B(a)),z3.ULE(p[i],B(b)))
                          for a,b in runs])
        def tree(at,i):
            if i==4:return z3.BoolVal(True)
            key=(i,json.dumps(at,sort_keys=True))
            if key in tree_cache:return tree_cache[key]
            groups={}
            for a,b in at.items():
                kk=json.dumps(b,sort_keys=True)
                if kk not in groups:groups[kk]=([],b)
                groups[kk][0].append(a)
            ans=z3.Or(*[z3.And(oneof(i,vs),tree(b,i+1))for vs,b in groups.values()])
            tree_cache[key]=ans
            return ans
        s.add(tree(trie,0))
    d=[[z3.BitVec(f'd{t}_{i}',4) for i in range(W)] for t in range(T+1)]
    ln=[None]+[z3.BitVec(f'len{t}',8) for t in range(1,T+1)]
    # First sum: p ++ reverse(p), with binary carries.
    c=z3.BoolVal(False)
    for i in range(W):
        v=(p[i] if i<h else p[n0-1-i] if i<n0 else B(0))+z3.If(c,B(1),B(0))
        new=z3.UGE(v,B(10))
        s.add(d[1][i]==z3.Extract(3,0,v-z3.If(new,B(10),B(0))))
        c=new
    s.add(ln[1]==B(n0+1,8))
    s.add(d[1][n0]==B(1,4))
    for t in range(1,T+1):
        s.add(z3.UGE(ln[t],B(n0+1+(t-1)//5,8)),z3.ULE(ln[t],B(n0+t,8)))
        rev=[]
        for i in range(W):
            v=B(0,4)
            for ll in range(n0+1,n0+t+1):
                v=z3.If(ln[t]==B(ll,8),d[t][ll-1-i] if i<ll else B(0,4),v)
            rev.append(v)
        s.add(z3.Or(*[d[t][i]!=rev[i] for i in range(W)]))
        if t==T:break
        c=z3.BoolVal(False)
        growth=z3.BoolVal(False)
        for i in range(W):
            v=z3.ZeroExt(1,d[t][i])+z3.ZeroExt(1,rev[i])+z3.If(c,B(1),B(0))
            new=z3.UGE(v,B(10))
            s.add(d[t+1][i]==z3.Extract(3,0,v-z3.If(new,B(10),B(0))))
            growth=z3.If(ln[t]==B(i+1,8),new,growth)
            c=new
        s.add(ln[t+1]==ln[t]+z3.If(growth,B(1,8),B(0,8)))
    for t in range(1,T-4):
        s.add(z3.UGT(ln[t+5],ln[t]))
    if T>=2:s.add(ln[2]==B(n0+2,8))
    k=h+jump
    def guard(t):
        bits=max(8,(9*W).bit_length())
        m=ln[t]-B(k,8)
        ans=[z3.UGT(ln[t],B(k,8)),z3.ULE(ln[t],B(2*k,8))]
        for i in range(k):
            ans.append(z3.If(z3.ULT(B(i,8),m),
                            z3.ZeroExt(1,d[t][i])+z3.ZeroExt(1,d[t][i+k])==B(9),
                            d[t][i]==B(9,4)))
        sm=sum((z3.ZeroExt(bits-4,x) for x in d[t][k:]),B(0,bits))
        ans.append(z3.URem(sm,B(9,bits))==B(1,bits))
        return z3.And(*ans)
    s.add(guard(T))
    for t in range(1,T):s.add(z3.Not(guard(t)))
    # All of these are already in the prior three-step landing's guarded tail.
    # A new bridge to them would not give a new future orbit or renewal type.
    L=10**(k-2)
    old_qs=[11*L]+[11*a*(L-1)+110 for a in (1,2,4,8)]
    for old_q in old_qs:
        old_n=(10**k-1)*old_q
        digits=[int(ch) for ch in str(old_n)[::-1]]
        digits += [0]*(W-len(digits))
        s.add(z3.Or(*[d[T][i]!=B(v,4) for i,v in enumerate(digits)]))
    bt=time.monotonic()
    status=s.check()
    out=dict(h=h,bridge=T,jump=jump,core=core,outer_zero=True,second_pair_positive=True,status=str(status),
             build_seconds=round(bt-start,3),solve_seconds=round(time.monotonic()-bt,3))
    if status==z3.sat:
        m=s.model();r=[m.eval(x).as_long()-9 for x in p]
        a=[max(v,0) for v in r]
        need=(8-sum(a))*5%9
        if h%2:
            a[h//2]=(8-sum(a))%9
        else:
            for i in range(h//2):
                add=min(need,9-max(a[i],a[h-1-i]))
                a[i]+=add;a[h-1-i]+=add;need-=add
            assert need==0
        A=sum(v*10**i for i,v in enumerate(a))
        q=10**h-A
        assert q%9==2 and 0<q<10**h
        ns=[(10**h-1)*q]
        for t in range(1,T+1):
            nn=sum(m.eval(x).as_long()*10**i for i,x in enumerate(d[t]))
            assert len(str(nn))==m.eval(ln[t]).as_long()
            assert ns[-1]+int(str(ns[-1])[::-1])==nn
            assert str(nn)!=str(nn)[::-1]
            ns.append(nn)
        Q,rem=divmod(ns[-1],10**k-1)
        assert rem==0 and Q%9==2 and 0<Q<10**k
        out.update(r=r,source_q=str(q),return_q=str(Q),numbers=list(map(str,ns)))
    if status==z3.unknown:out['reason']=s.reason_unknown()
    return out


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--h',type=int,default=14)
    p.add_argument('--steps',type=int,nargs='+',default=[7,8,9,10,11,12])
    p.add_argument('--jump',type=int,default=1)
    p.add_argument('--timeout',type=int,default=30000)
    p.add_argument('--seed',type=int,default=31)
    p.add_argument('--core',action='store_true')
    p.add_argument('--output',default='bv_zero_outer_results.jsonl')
    args=p.parse_args()
    for t in args.steps:
        ans=solve(args.h,t,args.jump,args.timeout,args.core,args.seed)
        print(json.dumps(ans),flush=True)
        with open(args.output,'a')as f:f.write(json.dumps(ans)+'\n')
