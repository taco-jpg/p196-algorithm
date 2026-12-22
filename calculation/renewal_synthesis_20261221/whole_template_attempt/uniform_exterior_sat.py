"""Synthesize complete scalar-band decimal cycles using exact physical carries.

No finite survival test: SAT would produce a fixed finite exterior for all band
lengths and a strictly growing all-time cycle. UNSAT is only this finite scope.
"""
import argparse,json,time,os
from pathlib import Path
import z3

REPO=Path(os.environ['P196_REPO']) if os.environ.get('P196_REPO') else next(p for p in Path(__file__).resolve().parents if (p/'lean/registry.json').is_file())

def build(T,W,base,clock,scalar,timeout_ms,odd_guard=False,root=None,prefix=None):
    solver=z3.SolverFor('QF_BV')
    solver.set(timeout=timeout_ms)
    bits=(2*base).bit_length()
    def bv(x):return z3.BitVecVal(x,bits)
    def bit(b):return z3.If(b,bv(1),bv(0))
    x=[[z3.BitVec(f'x_{t}_{k}',bits) for k in range(W)] for t in range(T)]
    lo=[[z3.Bool(f'l_{t}_{k}') for k in range(W+1)] for t in range(T)]
    hi=[[z3.Bool(f'h_{t}_{k}') for k in range(W)] for t in range(T)]
    dl=[[z3.BitVec(f'u_{t}_{k}',bits) for k in range(W)] for t in range(T)]
    dh=[[z3.BitVec(f'v_{t}_{k}',bits) for k in range(W)] for t in range(T)]
    bands=[];s=scalar
    for t in range(T):
        bands.append(s)
        s=2*((s+(s>=base))%base)
    if s!=scalar:raise ValueError('scalar phase does not close')
    assert sum(clock)>0
    for t in range(T):
        nt=(t+1)%T;g=clock[t%len(clock)];s=bands[t];c=s>=base;a=(s+c)%base
        assert s!=base-1
        solver.add(z3.Not(lo[t][0]),lo[t][W]==c,hi[t][W-1]==c,z3.UGT(x[t][0],bv(0)))
        if odd_guard:solver.add(z3.Or(*[(v&bv(1))==bv(1) for v in x[t]]))
        if root is not None:solver.add(x[t][0]==bv(root if t%2==0 else root-base+1))
        if prefix:
            for k,col in enumerate(prefix):solver.add(x[t][k]==bv(col[t%len(col)]))
        mismatches=[]
        for k in range(W):
            high_out=z3.BoolVal(bool(g)) if k==0 else hi[t][k-1]
            solver.add(z3.ULE(x[t][k],bv(2*base-2)),z3.ULE(dl[t][k],bv(base-1)),z3.ULE(dh[t][k],bv(base-1)))
            solver.add(x[t][k]+bit(lo[t][k])==dl[t][k]+bv(base)*bit(lo[t][k+1]))
            solver.add(x[t][k]+bit(hi[t][k])==dh[t][k]+bv(base)*bit(high_out))
            partner=bv(1) if g and k==0 else dh[t][k-1] if g else dh[t][k]
            solver.add(x[nt][k]==dl[t][k]+partner)
            mismatches.append(dl[t][k]!=partner)
        solver.add(z3.Or(*mismatches))
        if g:solver.add(dh[t][W-1]==bv(a))
    return solver,x,lo,hi,bands

def check_witness(data):
    b=data['base'];T=data['period'];B=data['exterior'];bands=data['bands'];g=data['clock']
    W=len(B[0]);total=0
    for t in range(T):
        s=bands[t];c=int(s>=b);a=(s+c)%b
        assert s!=b-1 and bands[(t+1)%T]==2*a
        # Two lengths check concrete arithmetic and boundary conventions. The
        # all-width argument additionally checks both band carries are fixed.
        for size in (5,12):
            P=B[t]+[s]*(size+total)+B[t][::-1]
            digits=[];carry=0;carries=[0]
            for p in P:
                v=p+carry;digits.append(v%b);carry=v//b;carries.append(carry)
            if carry:digits.append(carry)
            assert carry==g[t]
            assert carries[W]==c and carries[len(P)-W]==c
            Q=[a+d for a,d in zip(digits,digits[::-1])]
            target=B[(t+1)%T]+[bands[(t+1)%T]]*(size+total+g[t])+B[(t+1)%T][::-1]
            assert Q==target,(t,size)
            assert digits!=digits[::-1]
        total+=g[t]
    assert total>0
    return True

def solve_cnf(solver,x,conflicts):
    """Independent SAT backend, preserving named coefficient-bit proxies."""
    from pysat.solvers import Cadical195
    goal=z3.Goal()
    goal.add(*solver.assertions())
    proxies=[]
    for t,row in enumerate(x):
        out=[]
        for k,v in enumerate(row):
            bits=[]
            for j in range(v.size()):
                p=z3.Bool(f'proxy_{t}_{k}_{j}')
                goal.add(p==(z3.Extract(j,j,v)==1));bits.append(str(p))
            out.append(bits)
        proxies.append(out)
    cnf=z3.Then('simplify','bit-blast','tseitin-cnf')(goal)[0]
    names={};clauses=[]
    def lit(expr):
        neg=z3.is_not(expr);atom=expr.arg(0) if neg else expr
        assert z3.is_const(atom) and z3.is_bool(atom),atom
        key=str(atom)
        if key not in names:names[key]=len(names)+1
        return -names[key] if neg else names[key]
    for clause in cnf:
        if z3.is_true(clause):continue
        if z3.is_false(clause):clauses.append([]);continue
        clauses.append([lit(v) for v in clause.children()] if z3.is_or(clause) else [lit(clause)])
    print(json.dumps({'stage':'cnf','variables':len(names),'clauses':len(clauses)}),flush=True)
    with Cadical195(bootstrap_with=clauses) as sat:
        sat.conf_budget(conflicts)
        result=sat.solve_limited()
        stats=sat.accum_stats()
        model=set(sat.get_model() or []) if result else None
    rows=None
    if result:
        rows=[[sum(1<<j for j,key in enumerate(bits) if names[key] in model) for bits in row] for row in proxies]
    return result,rows,stats

def main():
    p=argparse.ArgumentParser();p.add_argument('--period',type=int,default=72);p.add_argument('--width',type=int,default=24)
    p.add_argument('--base',type=int,default=10);p.add_argument('--clock',default='10');p.add_argument('--scalar',type=int,default=8)
    p.add_argument('--timeout',type=float,default=30);p.add_argument('--out',default='uniform_exterior_result.json');p.add_argument('--root',type=int);p.add_argument('--prefix',type=int,default=0)
    p.add_argument('--backend',choices=['z3','cadical'],default='z3');p.add_argument('--conflicts',type=int,default=100000)
    p.add_argument('--odd-guard',action='store_true',help='Reproduce the earlier stronger odd-coefficient guard.');a=p.parse_args()
    assert a.period%len(a.clock)==0
    clock=list(map(int,a.clock))*(a.period//len(a.clock));start=time.monotonic()
    prefix=None
    if a.prefix:
        import re,ast
        src=(REPO/'calculation/decimal_frontier/lattice_formats/p8_scc.txt').read_text().splitlines()[3]
        prefix=[ast.literal_eval(w) for w in re.findall(r'\[[^\]]*\]',src.split('path=')[1].split(' cyc=')[0])][:a.prefix]
    solver,x,lo,hi,bands=build(a.period,a.width,a.base,clock,a.scalar,int(1000*a.timeout),odd_guard=a.odd_guard,root=a.root,prefix=prefix)
    built=time.monotonic();print(json.dumps({'stage':'built','period':a.period,'width':a.width,'seconds':built-start}),flush=True)
    cnf_rows=None;stats=None
    if a.backend=='cadical':
        answer,cnf_rows,stats=solve_cnf(solver,x,a.conflicts)
        status=z3.sat if answer is True else z3.unsat if answer is False else z3.unknown
    else:status=solver.check()
    elapsed=time.monotonic()-built
    result={'base':a.base,'period':a.period,'width':a.width,'root':a.root,'prefix_columns':a.prefix,'clock':clock,'bands':bands,'status':str(status),'solver_seconds':elapsed,'timeout_seconds':a.timeout,'scope':'exact fixed-width scalar-band exterior with an actual normalized-digit mismatch in every phase'}
    if a.odd_guard:result['scope']+=' and the earlier stronger odd-coefficient guard'
    if status==z3.sat:
        if cnf_rows is not None:result['exterior']=cnf_rows
        else:
            model=solver.model();result['exterior']=[[model.eval(v).as_long() for v in row] for row in x]
        check_witness(result)
        result['verified_arithmetic']=True
    elif status==z3.unknown:result['reason']='conflict budget' if a.backend=='cadical' else solver.reason_unknown()
    result['backend']=a.backend
    if stats:result['sat_stats']=stats
    Path(a.out).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('exterior','clock','bands')}),flush=True)

if __name__=='__main__':main()
