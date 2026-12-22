"""Constructive two-phase/two-band renewal with ancestral-prefix constraints.

SAT is only a candidate: both concrete parameter values are linked, then a
separate all-parameter carry proof is required. UNKNOWN is never an exclusion.
"""
import argparse,json,time
import z3 as Z

def solve(seconds=120,steps=16,p=3,v=5,sample_prefixes=False,selected_ports=False):
    so=Z.SolverFor('QF_BV');so.set(timeout=1000*seconds)
    bands={}
    def digits(name,n):
        ds=[Z.BitVec(f'{name}_{i}',4) for i in range(n)]
        for d in ds:so.add(Z.ULE(d,9))
        bands[name]=ds
        return ds
    A,U,B,V,C=digits('A',5),digits('U',p),digits('B',3),digits('V',v),digits('C',5)
    D,W,E,J,F=digits('D',5),digits('W',p),digits('E',6 if selected_ports else 7),digits('J',v),digits('F',5)
    so.add(A[0]!=0,D[0]!=0)
    so.add(Z.Or([d!=U[0] for d in U+V]))
    # Each mode's last guarded-input outer difference prefix must admit
    # 49 quotient-prefix predecessors. This is exactly the complete kernel5
    # membership condition, encoded by its compact local transition relation.
    def ancestry(name,head,tail):
        rows=[[Z.BitVec(f'{name}_r_{t}_{i}',6) for i in range(5)] for t in range(50)]
        for row in rows:
            for r in row:so.add(r>=-9,r<=9)
            so.add(row[0]>=-8)
        for i in range(5):so.add(rows[-1][i]==Z.ZeroExt(2,head[i])-Z.ZeroExt(2,tail[-1-i]))
        for t in range(49):
            row,nxt=rows[t],rows[t+1]
            lo=[];borrow=Z.BitVecVal(1,6)
            for r in row:
                z=r-borrow;borrow=Z.If(z<0,Z.BitVecVal(1,6),Z.BitVecVal(0,6))
                lo.append(z+10*borrow)
            inner=Z.BitVec(f'{name}_inner_{t}',1)
            borrow=Z.ZeroExt(5,inner);hi=[None]*5
            for i in range(4,-1,-1):
                z=-row[i]-borrow;borrow=Z.If(z<0,Z.BitVecVal(1,6),Z.BitVecVal(0,6))
                hi[i]=z+10*borrow
            g=borrow==1
            for i in range(5):
                so.add(nxt[i]==lo[i]-Z.If(g,Z.BitVecVal(8,6) if i==0 else hi[i-1],hi[i]))
    if selected_ports:
        # Reuse phases 0 and 4 of the existing p8 outer-port cycle. Both
        # signed prefixes are in the independently computed ancestry kernel.
        targets=((8,-4,-9,-7,-8),(8,-1,8,4,-7))
        for (head,tail),r in zip(((A,C),(D,F)),targets):
            for i in range(5):so.add(Z.ZeroExt(2,head[i])-Z.ZeroExt(2,tail[-1-i])==r[i])
    elif sample_prefixes:
        survivors=[(7,4,5,6,-1),(7,4,5,-3,-5),(7,4,5,6,4),
                   (7,9,-9,-1,-9),(7,4,5,-1,5),(7,4,-4,8,5),
                   (7,9,-9,8,0),(7,4,5,-3,8)]
        for head,tail in ((A,C),(D,F)):
            so.add(Z.Or([Z.And([Z.ZeroExt(2,head[i])-Z.ZeroExt(2,tail[-1-i])==r[i] for i in range(5)]) for r in survivors]))
    else:
        ancestry('mode0',A,C);ancestry('mode1',D,F)
    phase_lengths={};records=[]
    def path(name,leg,sz,x,xp):
        leg_steps=(12 if leg==0 else 20) if selected_ports else steps
        h=len(x);k=len(xp);width=2*k;nb=(width+2).bit_length()
        sw=(9*max(len(x),len(xp))).bit_length()+1
        for word in (x,xp):
            total=sum((Z.ZeroExt(sw-4,d) for d in word),Z.BitVecVal(0,sw))
            so.add(Z.URem(total,9)==1)
        ns=[Z.BitVec(f'{name}_n_{t}',nb) for t in range(leg_steps+1)]
        ds=[[Z.BitVec(f'{name}_d_{t}_{i}',4) for i in range(width)] for t in range(leg_steps+1)]
        so.add(ns[0]==2*h,ns[-1]==width,ns[1]==2*h+1)
        first=list(reversed(x+[9-d for d in x]));last=list(reversed(xp+[9-d for d in xp]))
        for i in range(width):so.add(ds[0][i]==(first[i] if i<len(first) else 0),ds[-1][i]==last[i])
        offsets=[]
        for t,row in enumerate(ds):
            low=max(2*h,width-(leg_steps-t));high=min(width,2*h+t)
            so.add(Z.UGE(ns[t],low),Z.ULE(ns[t],high))
            if selected_ports:so.add(ns[t]==2*h+(t+1)//2)
            for i,d in enumerate(row):
                so.add(Z.ULE(d,9),Z.Implies(Z.ULE(ns[t],i),d==0),Z.Implies(ns[t]==i+1,d!=0))
            for ell in range(low,high+1):
                so.add(Z.Implies(ns[t]==ell,Z.Or([row[i]!=row[ell-1-i] for i in range(ell//2)])))
            offsets.append(Z.ZeroExt(16-nb,ns[t])-Z.BitVecVal(2*h,16))
        if leg in phase_lengths:
            for x1,x2 in zip(offsets,phase_lengths[leg]):so.add(x1==x2)
        else:phase_lengths[leg]=offsets
        for t in range(leg_steps):
            row=ds[t];nxt=ds[t+1]
            so.add(Z.Or(ns[t+1]==ns[t],ns[t+1]==ns[t]+1))
            cs=[Z.BitVec(f'{name}_c_{t}_{i}',1) for i in range(width+1)]
            so.add(cs[0]==0,cs[-1]==0)
            for i in range(width):
                rev=Z.BitVecVal(0,4)
                for ell in range(max(2*h,i+1,width-(leg_steps-t)),min(width,2*h+t)+1):
                    rev=Z.If(ns[t]==ell,row[ell-1-i],rev)
                so.add(Z.ZeroExt(1,row[i])+Z.ZeroExt(1,rev)+Z.ZeroExt(4,cs[i])==Z.ZeroExt(1,nxt[i])+10*Z.ZeroExt(4,cs[i+1]))
        records.append((name,ds,ns))
    for sz in (1,2):
        x0=A+U*sz+B+V*sz+C
        x1=D+W*sz+E+J*sz+F
        next0=A+U*(sz+1)+B+V*(sz+1)+C
        path(f'a{sz}',0,sz,x0,x1)
        path(f'b{sz}',1,sz,x1,next0)
    start=time.monotonic();status=so.check()
    result={'status':str(status),'seconds':time.monotonic()-start,'steps_per_leg':[12,20] if selected_ports else [steps,steps],'periods':[p,v], 'sizes':[1,2], 'ancestry_depth':49,'sample_prefixes':sample_prefixes,'selected_ports':selected_ports,'claim':'candidate synthesis only'}
    if status==Z.unknown:result['reason']=so.reason_unknown()
    if status==Z.sat:
        model=so.model();ev=lambda x:model.eval(x).as_long()
        result['bands']={name:''.join(str(ev(d)) for d in ds) for name,ds in bands.items()}
        result['orbits']={}
        for name,ds,ns in records:
            vals=[''.join(str(ev(d)) for d in reversed(row[:ev(nn)])) for row,nn in zip(ds,ns)]
            if not all(int(b)==int(a)+int(a[::-1]) for a,b in zip(vals,vals[1:])):raise RuntimeError('integer replay mismatch')
            if not all(x!=x[::-1] for x in vals):raise RuntimeError('palindrome in candidate')
            result['orbits'][name]=vals
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--seconds',type=int,default=120);ap.add_argument('--steps',type=int,default=16)
    ap.add_argument('--p',type=int,default=3);ap.add_argument('--v',type=int,default=5)
    ap.add_argument('--sample-prefixes',action='store_true')
    ap.add_argument('--selected-ports',action='store_true')
    ar=ap.parse_args();print(json.dumps(solve(ar.seconds,ar.steps,ar.p,ar.v,ar.sample_prefixes,ar.selected_ports)),flush=True)
