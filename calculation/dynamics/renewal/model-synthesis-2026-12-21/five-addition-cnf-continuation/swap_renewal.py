"""Constructive two-mode X07 pairword return with independent counters.

Mode 0: A U^m J V^n C.
Mode 1: D W^n E Z^m F, where |W|=|V| and |Z|=|U|.

The first leg swaps band order and increases the middle collar. The second
leg restores mode 0 with (m,n)->(m+1,n+1). Endpoints need complete pairword
equality, not equality of a particular digit splitter. No charge restriction
or quotient-ancestry filter is imposed. SAT at a finite grid is a candidate,
not an all-parameter proof.
"""
import argparse,hashlib,json,resource,time
from pathlib import Path
from pairword_cnf import Circuit,PairwordEngine,verify_candidate_path


def run(outer=8,middle=3,delta=3,u=3,v=5,grid=((4,4),(4,5),(5,4)),
        clock0='10'*6,clock1='10'*10,ports='selected',seconds=90,solver='g4'):
    assert set(clock0+clock1)<={'0','1'}
    assert sum(map(int,clock0))==2*delta
    assert sum(map(int,clock1))==2*(u+v-delta)
    assert min(outer,middle,middle+delta,u,v)>0
    t0=time.monotonic();c=Circuit(solver);e=PairwordEngine(c,10)
    lengths={'A':outer,'U':u,'J':middle,'V':v,'C':outer,
             'D':outer,'W':v,'E':middle+delta,'Z':u,'F':outer}
    blocks={name:e.digits(length) for name,length in lengths.items()}
    A,U,J,V,C=(blocks[k] for k in ('A','U','J','V','C'))
    D,W,E,Z,F=(blocks[k] for k in ('D','W','E','Z','F'))
    c.clause(A[0]);c.clause(D[0])

    def mode0(m,n):return A+U*m+J+V*n+C
    def mode1(n,m):return D+W*n+E+Z*m+F

    records=[]
    for m,n in grid:
        b0=mode0(m,n);b1=mode1(n,m);b2=mode0(m+1,n+1)
        p0=e.template_pairword(b0);p1=e.template_pairword(b1);p2=e.template_pairword(b2)
        if ports=='selected':
            for row,values in ((p0,[17,5,0,2,1]),(p1,[17,8,17,13,2])):
                for coeff,value in zip(row,values):c.eq_word(coeff,c.const(value,e.pw))
        elif ports!='free':raise ValueError(ports)
        d0=e.path(p0,p1,list(map(int,clock0)))
        d1=e.path(p1,p2,list(map(int,clock1)))
        records.append(((m,n),p0,p1,p2,d0,d1))
    build_seconds=time.monotonic()-t0
    out=c.solve(seconds)
    out['build_seconds']=build_seconds
    out['configuration']={'outer':outer,'middle0':middle,'middle1':middle+delta,
                          'u':u,'v':v,'grid':[list(x) for x in grid],
                          'clock0':clock0,'clock1':clock1,'ports':ports,
                          'endpoint':'complete pairword equality',
                          'source_split':'arbitrary canonical legal realization of the complement-generated pairword',
                          'phase_map':'mode0(m,n)->mode1(n,m)->mode0(m+1,n+1)',
                          'charge_restriction':False,'ancestry_restriction':False,
                          'safety':'actual normalized digit mismatch at every phase; canonical nonpalindromic source'}
    out['scope']='Finite linked-grid candidate synthesis only. No infinite decimal orbit is certified.'
    out['prior_model_difference']='Independent counters; swapped 3/5 versus 5/3 band order; complete pairword endpoints; no charge or ancestry condition; direct CNF arithmetic.'
    if out['status']=='sat':
        model=out.pop('_model')
        out['blocks']={name:[c.eval_word(d,model) for d in ds] for name,ds in blocks.items()}
        out['verified_grid_paths']=[]
        for params,p0,p1,p2,d0,d1 in records:
            leg0=verify_candidate_path(e,c,p0,p1,d0,model)
            leg1=verify_candidate_path(e,c,p1,p2,d1,model)
            # The actual endpoint of leg0 may differ from the canonical start
            # of leg1, but their pairwords agree, hence their first sums agree.
            a=int(leg0['numbers'][-1]);expected=int(leg1['numbers'][1])
            assert a+int(str(a)[::-1])==expected
            out['verified_grid_paths'].append({'parameters':list(params),'leg0':leg0,'leg1':leg1})
    out['source_sha256']={p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
                          for p in ['pairword_cnf.py','swap_renewal.py']}
    out['max_rss_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    c.close()
    return out


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--outer',type=int,default=8);ap.add_argument('--middle',type=int,default=3)
    ap.add_argument('--delta',type=int,default=3);ap.add_argument('--u',type=int,default=3);ap.add_argument('--v',type=int,default=5)
    ap.add_argument('--grid',default='4,4:4,5:5,4')
    ap.add_argument('--clock0',default='10'*6);ap.add_argument('--clock1',default='10'*10)
    ap.add_argument('--ports',choices=['selected','free'],default='selected')
    ap.add_argument('--seconds',type=float,default=90);ap.add_argument('--solver',default='g4')
    ap.add_argument('--output',default='swap_result.json')
    ar=ap.parse_args()
    grid=tuple(tuple(map(int,x.split(','))) for x in ar.grid.split(':'))
    result=run(ar.outer,ar.middle,ar.delta,ar.u,ar.v,grid,ar.clock0,ar.clock1,ar.ports,ar.seconds,ar.solver)
    Path(ar.output).write_text(json.dumps(result,indent=2)+'\n')
    printed={k:v for k,v in result.items() if k not in ('verified_grid_paths',)}
    print(json.dumps(printed),flush=True)
