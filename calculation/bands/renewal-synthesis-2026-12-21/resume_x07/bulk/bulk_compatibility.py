"""Periodic bulk compatibility for the independent-counter swap ansatz.

This is not a finite decimal orbit. It retains distinct cyclic ascending and
descending carries, including both inlet possibilities on a neutral-nine row.
The outer-cross-field cell deliberately requires spatial nonconstancy; it does
not exclude constant outer fields or a different template.
"""
import argparse,hashlib,json,math,resource,sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from pairword_cnf import PairwordEngine
from cadical_swap import BudgetCircuit


def normalize_numeric(word,carry):
    ds=[]
    for p in word:
        carry,d=divmod(p+carry,10);ds.append(d)
    return ds,carry


def periodic_numeric(word,growth,low_in,high_in):
    lo,a=normalize_numeric(word,low_in)
    high_rev,b=normalize_numeric(word[::-1],high_in)
    assert a==low_in and b==high_in
    hi=high_rev[::-1]
    return [lo[i]+hi[(i-growth)%len(word)] for i in range(len(word))]


def periodic_step(c,e,word,growth):
    low_in=c.new();carry=low_in;lo=[]
    for p in word:
        d,carry=e.column(p,carry);lo.append(d)
    c.equate(carry,low_in)
    high_in=c.new();carry=high_in;rev=[]
    for p in reversed(word):
        d,carry=e.column(p,carry);rev.append(d)
    c.equate(carry,high_in)
    hi=rev[::-1]
    nxt=[c.add(lo[i],hi[(i-growth)%len(word)]) for i in range(len(word))]
    return nxt,(low_in,high_in)


def nonconstant(c,word):
    c.clause([c.xor(a,b) for p in word[1:] for a,b in zip(p,word[0])])


def solve(include_chambers=True,conflicts=100000,chamber_scope='both'):
    build_start=time.monotonic()
    c=BudgetCircuit('cadical195');c.conflict_limit=conflicts
    e=PairwordEngine(c,10)
    u,v,J,E=3,5,3,6
    U=e.digits(u);V=e.digits(v);W=e.digits(v);Z=e.digits(u)
    blocks={'U':U,'V':V,'W':W,'Z':Z}
    clock0=[1,0]*6;clock1=[1,0]*10
    paths=[]

    def field(a,b,ia,ib,length):
        return [c.add(a[ia(i)%len(a)],e.complement(b[ib(i)%len(b)]))
                for i in range(length)]

    def path(name,source,target,clock,require_nonconstant=False):
        row=source;rows=[row];inlets=[]
        if require_nonconstant:nonconstant(c,row)
        for g in clock:
            row,ports=periodic_step(c,e,row,g)
            rows.append(row);inlets.append(ports)
            if require_nonconstant:nonconstant(c,row)
        for a,b in zip(row,target):c.eq_word(a,b)
        paths.append((name,source,target,clock,rows,inlets,require_nonconstant))

    cross0=field(U,V,lambda i:i,lambda i:-1-i,math.lcm(u,v))
    cross1=field(W,Z,lambda i:i,lambda i:-1-i,math.lcm(u,v))
    path('outer_0_to_1',cross0,cross1,clock0,True)
    path('outer_1_to_0',cross1,cross0,clock1,True)
    if include_chambers:
        for m in range(v//math.gcd(u,v)):
            p0=field(V,V,lambda i:i-u*m-J,lambda i:-1-i,v)
            p1=field(W,W,lambda i:i,lambda i:u*m+E-1-i,v)
            p2=field(V,V,lambda i:i-u*(m+1)-J,lambda i:-1-i,v)
            path(f'V_chamber_m{m}_0_to_1',p0,p1,clock0)
            path(f'V_chamber_m{m}_1_to_0',p1,p2,clock1)
        if chamber_scope=='both':
            for n in range(u//math.gcd(u,v)):
                p0=field(U,U,lambda i:i,lambda i:v*n+J-1-i,u)
                p1=field(Z,Z,lambda i:i-v*n-E,lambda i:-1-i,u)
                p2=field(U,U,lambda i:i,lambda i:v*(n+1)+J-1-i,u)
                path(f'U_chamber_n{n}_0_to_1',p0,p1,clock0)
                path(f'U_chamber_n{n}_1_to_0',p1,p2,clock1)
    build_seconds=time.monotonic()-build_start
    result=c.solve(None)
    result['build_seconds']=build_seconds
    result['configuration']={'u':u,'v':v,'J':J,'E':E,'clock0':'10'*6,'clock1':'10'*10,
       'periods':{'outer':15,'V_chamber':5,'U_chamber':3},
       'm_residues':list(range(5)) if include_chambers else [],
       'n_residues':list(range(3)) if include_chambers and chamber_scope=='both' else [],
       'paths':len(paths),'include_chambers':include_chambers,
       'chamber_scope':chamber_scope if include_chambers else 'outer only',
       'parameter_domain':('unbounded independent counter quadrant' if chamber_scope=='both' else 'n-dominant cone 5n-3m >= a fixed buffer'),
       'cone_preservation':('not used' if chamber_scope=='both' else '(m,n)->(m+1,n+1) increases 5n-3m by 2'),
       'outer_restriction':'spatially nonconstant at every periodic layer',
       'constant_outer_fields':'not covered',
       'carry_inlets':'independent cyclic ascending and descending bits at each layer',
       'self_overlap_fields':'may be constant, including neutral nine',
       'physical_exterior_or_centre':'not modeled'}
    result['scope']='Nonconstant outer-cross-field periodic bulk compatibility for this precise latent 3/5 ->5/3 counter-exchange family. No whole decimal orbit or general X07 exclusion.'
    if result['status']=='sat':
        model=result.pop('_model')
        result['blocks']={name:[c.eval_word(d,model) for d in ds] for name,ds in blocks.items()}
        result['verified_periodic_paths']=[]
        for name,src,dst,clock,rows,inlets,nontriv in paths:
            vals=[[c.eval_word(p,model) for p in row] for row in rows]
            ports=[(int(model[abs(a)]==(a>0)),int(model[abs(b)]==(b>0))) for a,b in inlets]
            for t,g in enumerate(clock):
                assert periodic_numeric(vals[t],g,*ports[t])==vals[t+1]
            target=[c.eval_word(p,model) for p in dst]
            assert vals[-1]==target
            if nontriv:assert all(len(set(row))>1 for row in vals)
            result['verified_periodic_paths'].append({'name':name,'period':len(src),
                     'clock':''.join(map(str,clock)),'rows':vals,'inlets':ports})
    result['source_sha256']={str(path.relative_to(Path(__file__).resolve().parents[1])):hashlib.sha256(path.read_bytes()).hexdigest()
      for path in [Path(__file__).resolve(),Path(__file__).resolve().parents[1]/'pairword_cnf.py',Path(__file__).resolve().parents[1]/'cadical_swap.py']}
    c.close()
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--outer-only',action='store_true')
    ap.add_argument('--chamber',choices=['both','n-dominant'],default='both')
    ap.add_argument('--conflicts',type=int,default=100000)
    ap.add_argument('--output',default='bulk_result.json')
    a=ap.parse_args()
    out=solve(not a.outer_only,a.conflicts,a.chamber)
    Path(a.output).write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='verified_periodic_paths'}),flush=True)
