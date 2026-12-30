#!/usr/bin/env python3
"""Incremental spatial synthesis from an exact periodic root interface.

Each added column is an entire closed temporal history. The CNF is shared
across all widths and all band-target assumptions. A candidate closes the
whole rooted half-line, then receives independent literal carry validation.
No failed or capped search proves a statement about unrestricted exteriors.
"""
from __future__ import annotations
import argparse,json,time,sys
from pathlib import Path
from typing import Any
from pysat.solvers import Solver

DEPS=Path(__file__).resolve().parent.parent/'t12_attempt'
sys.path.insert(0,str(DEPS))
import bandsat

TRUE=10**12
FALSE=-TRUE

class CNF:
    def __init__(self,solver='cadical195'):
        self.solver=Solver(name=solver)
        self.nv=0;self.nc=0
    def new(self):
        self.nv+=1;return self.nv
    def add(self,cl):
        if TRUE in cl:return
        cl=[x for x in cl if x!=FALSE]
        self.solver.add_clause(cl);self.nc+=1
    def onehot(self,n):
        vs=[self.new() for _ in range(n)]
        self.add(vs)
        for i in range(n):
            for j in range(i):self.add([-vs[i],-vs[j]])
        return vs
    def bit(self,b):return TRUE if b else FALSE
    def carry(self,p,cin,cout):
        for v in range(19):
            if v<9:self.add([-p[v],-cout])
            elif v>9:self.add([-p[v],cout])
            else:
                self.add([-p[v],-cin,cout]);self.add([-p[v],cin,-cout])
    def digit(self,p,c):
        ds=self.onehot(10)
        if isinstance(p,int):
            self.add([c,ds[p%10]])
            self.add([-c,ds[(p+1)%10]])
        else:
            for v in range(19):
                self.add([-p[v],c,ds[v%10]])
                self.add([-p[v],-c,ds[(v+1)%10]])
        return ds

def literal_step(row:list[int], inlet:int):
    n=len(row);a=[0]*(n+1);b=[0]*(n+1);b[-1]=inlet
    for i,x in enumerate(row):a[i+1]=(x+a[i])//10
    for i in range(n-1,-1,-1):b[i]=(row[i]+b[i+1])//10
    lo=[(x+a[i])%10 for i,x in enumerate(row)]
    hi=[(x+b[i+1])%10 for i,x in enumerate(row)]
    g=b[0]
    out=[lo[i]+(hi[i] if not g else (1 if i==0 else hi[i-1])) for i in range(n)]
    return out,g,a[-1]

def prefix_interface(rows,clock):
    N=len(rows);w=len(rows[0]);assert w>0
    c=[];masks=[]
    for t,row in enumerate(rows):
        assert len(row)==w and all(0<=v<=18 for v in row)
        valid=[];low=None
        for bit in (0,1):
            out,g,al=literal_step(row,bit)
            if out==rows[(t+1)%N] and g==clock[t]:valid.append(bit)
            low=al
        assert valid,(t,'invalid prefix')
        c.append(low);masks.append(sum(1<<v for v in valid))
    return c,masks,[row[-1] for row in rows]

class Extension:
    def __init__(self,prefix,clock,solver='cadical195'):
        self.prefix=prefix;self.clock=clock;self.N=len(clock);self.E=CNF(solver)
        self.source_c,self.source_A,self.source_x=prefix_interface(prefix,clock)
        self.alpha=[self.E.bit(v) for v in self.source_c]
        self.beta=[self.E.new() for _ in clock]
        for b,mask in zip(self.beta,self.source_A):
            if mask==1:self.E.add([-b])
            elif mask==2:self.E.add([b])
            else:assert mask==3
        self.hi_prev=[self.E.digit(x,b) if g else None
                      for x,b,g in zip(self.source_x,self.beta,self.clock)]
        self.columns=[]
    def extend(self):
        E=self.E;N=self.N
        p=[E.onehot(19) for _ in range(N)]
        an=[E.new() for _ in range(N)];bn=[E.new() for _ in range(N)]
        lo=[];hi=[]
        for t in range(N):
            E.carry(p[t],self.alpha[t],an[t])
            E.carry(p[t],bn[t],self.beta[t])
            lo.append(E.digit(p[t],self.alpha[t]) if self.clock[t] else None)
            hi.append(E.digit(p[t],bn[t]) if self.clock[t] else None)
        for t,g in enumerate(self.clock):
            if g:
                partner=self.hi_prev[t]
                for a in range(10):
                    for b in range(10):E.add([-lo[t][a],-partner[b],p[(t+1)%N][a+b]])
            else:
                # Direct exact table: no auxiliary decimal digits at a
                # nonoverflow phase. The two carry relations above remain.
                for v in range(19):
                    for a in (0,1):
                        for b in (0,1):
                            y=(v+a)%10+(v+b)%10
                            E.add([-p[t][v],self.alpha[t] if not a else -self.alpha[t],
                                   bn[t] if not b else -bn[t],p[(t+1)%N][y]])
        self.columns.append(p);self.alpha=an;self.beta=bn;self.hi_prev=hi
    def assumptions(self,target):
        _,As,Bs,_,Hs=target['background'];r=target['rotation'];s=len(target['V'])
        lits=[]
        for t,g in enumerate(self.clock):
            lits.append(self.alpha[t] if As[t][r] else -self.alpha[t])
            lits.append(self.beta[t] if Bs[t][r] else -self.beta[t])
            if g:lits.append(self.hi_prev[t][Hs[t][(r-1)%s]])
        if FALSE in lits:return None
        lits=list(dict.fromkeys(x for x in lits if x!=TRUE))
        if any(-x in lits for x in lits):return None
        return lits
    def model_rows(self):
        m=set(x for x in self.E.solver.get_model() if x>0)
        return [self.prefix[t]+[next(v for v in range(19) if p[t][v] in m) for p in self.columns] for t in range(self.N)]

def validate(rows,target,clock):
    bg=target['background'][0];rot=target['rotation'];s=len(target['V']);N=len(clock)
    # Absorb a short initial band segment so the output exterior ends at
    # phase zero of the centre-bearing tile.
    pad=(-rot)%s
    root=[row+[bg[t][(rot+i)%s] for i in range(pad)] for t,row in enumerate(rows)]
    for t,row in enumerate(root):
        src=row+bg[t]*30
        for far in (0,1):
            got,g,_=literal_step(src,far)
            want=root[(t+1)%N]+bg[t+1]*30
            assert g==clock[t]
            assert got[:len(row)+6*s]==want[:len(row)+6*s],(t,far)
    return root

def targets(clock,all_phases):
    out=[]
    for base,centre in [([5,11,8],[13,2,13]),([13,7,10],[5,16,5])]:
        base_rows=bandsat.background(base,clock,10)[0]
        for tau in (range(0,24,4) if all_phases else [0]):
            V=base_rows[tau]
            bg=bandsat.background(V,clock,10)
            assert bg[0][-1]==V
            for r in range(len(V)):
                out.append({'base_V':base,'base_C':centre,'tau':tau,'V':V,'rotation':r,'background':bg})
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--case',type=int,default=69)
    ap.add_argument('--prefixes',type=Path,default=DEPS/'birth_prefixes.json')
    ap.add_argument('--max-width',type=int,default=60,help='Added exterior columns beyond the fixed prefix')
    ap.add_argument('--conflicts',type=int,default=1000,help='Conflict budget per target and added width')
    ap.add_argument('--seconds',type=float,default=300)
    ap.add_argument('--all-phases',action='store_true')
    ap.add_argument('--control',action='store_true')
    ap.add_argument('--output',type=Path,required=True)
    a=ap.parse_args();t0=time.monotonic()
    if a.control:
        known=json.loads((DEPS/'control_w9.json').read_text())['exterior_rows']
        prefix=[row[:30] for row in known];clock=[int(t%4==0) for t in range(12)]
        V=[5,18,4,8,1,15,4,0,5]
        ts=[{'base_V':V,'base_C':None,'tau':0,'V':V,'rotation':0,'background':bandsat.background(V,clock,10)}]
    else:
        chosen=next(x for x in json.loads(a.prefixes.read_text()) if x['id']==a.case)
        prefix=chosen['rows'];clock=[int(t%4==0) for t in range(len(prefix))]
        ts=targets(clock,a.all_phases)
    obj=Extension(prefix,clock)
    events=[];counts={'SAT':0,'UNSAT':0,'UNKNOWN_CONFLICT_LIMIT':0}
    a.output.parent.mkdir(parents=True,exist_ok=True)
    log=a.output.with_suffix('.jsonl').open('w')
    def record(d):
        events.append(d);log.write(json.dumps(d)+'\n');log.flush()
    stop='SEARCH_BUDGET';candidate=None
    for width in range(a.max_width+1):
        if width:obj.extend()
        summary=dict(counts)
        for target in ts:
            if time.monotonic()-t0>=a.seconds:break
            assump=obj.assumptions(target)
            before=time.monotonic()
            if assump is None:res=False
            else:
                obj.E.solver.conf_budget(a.conflicts)
                res=obj.E.solver.solve_limited(assumptions=assump)
            status='SAT' if res is True else 'UNSAT' if res is False else 'UNKNOWN_CONFLICT_LIMIT'
            counts[status]+=1
            event={'width':width,'V':target['V'],'tau':target['tau'],'rotation':target['rotation'],
                   'status':status,'elapsed_seconds':time.monotonic()-before,'variables':obj.E.nv,'clauses':obj.E.nc}
            record(event)
            if res is True:
                root=validate(obj.model_rows(),target,clock)
                candidate={k:v for k,v in target.items() if k!='background'}
                candidate.update({'root_rows':root,'clock':clock,'prefix_case':None if a.control else a.case,
                                  'literal_prefix_check':'PASS: all phases, both distant carry inlets'})
                stop='CANDIDATE_EXTERIOR';break
        print(json.dumps({'case':a.case,'added_width':width,'counts':counts,'seconds':time.monotonic()-t0}),flush=True)
        if candidate or time.monotonic()-t0>=a.seconds:break
    else:stop='WIDTH_BUDGET'
    result={'encoder':'direct_nonoverflow_table_v2','control':a.control,'status':stop,'case':None if a.control else a.case,'prefix_width':len(prefix[0]),'period':len(clock),'max_added_width':a.max_width,
            'conflict_limit_per_query':a.conflicts,'wall_budget_seconds':a.seconds,'elapsed_seconds':time.monotonic()-t0,
            'counts':counts,'candidate':candidate,
            'scope':'Specified fixed periodic prefix, strict periodic band boundary, tested widths and band phases only. A candidate exterior still requires a complete-number return and uniform pumping validation.'}
    a.output.write_text(json.dumps(result,indent=2)+'\n');log.close()
    print(json.dumps(result),flush=True)

if __name__=='__main__':main()
