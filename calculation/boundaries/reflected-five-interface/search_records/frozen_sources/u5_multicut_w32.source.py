#!/usr/bin/env python3
"""Exact U5 exterior search with one global selector for five bulk cuts.

The coefficient/carry clauses are imported from the existing root_sat builder.
A successful model is padded by the actual periodic columns back to cut zero,
independently replayed, and sent to the existing Lean MEdge source generator.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

U5=Path('/workspace/scratch/8c01f252c704/u5_candidate')
sys.path.insert(0,str(U5))
import root_sat as base
from extract_u5 import emit
from u5_cut_interfaces import derive


class CutSelector:
    def __init__(self,interfaces):
        self.interfaces=interfaces;self.literals=None;self.encoder=None

    def attach(self,E):
        if self.literals is None:
            self.encoder=E
            self.literals=E.varlits(len(self.interfaces))
            E.amo(self.literals);E.add(self.literals)
        assert E is self.encoder

    def endpoint(self,E,t):
        self.attach(E);low=E.new();high=E.new()
        for literal,port in zip(self.literals,self.interfaces):
            E.add([-literal,low if port['low'][t] else -low])
            E.add([-literal,high if port['high'][t] else -high])
        return low,high

    def lag_constraint(self,E,t,digits):
        self.attach(E)
        for literal,port in zip(self.literals,self.interfaces):
            E.add([-literal,digits[port['lag'][t]]])


def rotated_target(target,port):
    out=dict(target)
    for key in ('low','high','lag'):out[key]=port[key]
    out['rows']=[dict(frame,low=port['low'][t],high=port['high'][t],lag=port['lag'][t])
                 for t,frame in enumerate(target['rows'])]
    return out


def pad_to_original(model,target,interfaces):
    cut=model['selected_cut'];port=interfaces[cut]
    base.validate(model,rotated_target(target,port))
    padding=port['padding_columns'];K=model['width'];T=target['period']
    out=dict(model)
    out['search_width']=K;out['padding_columns']=padding
    out['width']=K+len(padding)
    out['rows']=[model['rows'][t]+[target['rows'][t]['bulk'][j] for j in padding]
                 for t in range(T)]
    out['low']=[model['low'][t]+[interfaces[(j+1)%5]['low'][t] for j in padding]
                for t in range(T)]
    out['high']=[model['high'][t]+[interfaces[(j+1)%5]['high'][t] for j in padding]
                 for t in range(T)]
    base.validate(out,target)
    out['validation']='selected interface and padded original target replayed by integer equations; Lean compilation required'
    return out


def source_hash(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--target',type=Path,default=U5/'target.json')
    parser.add_argument('--width',type=int,default=32)
    parser.add_argument('--seconds',type=int,default=600)
    parser.add_argument('--solver',default='cadical195')
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    assert args.solver.startswith('cadical'), 'This driver uses CaDiCaL conflict budgets.'
    target=json.loads(args.target.read_text());cuts=derive(target)
    selector=CutSelector(cuts['interfaces']);start=time.monotonic()
    E,X,L,H,guards=base.build(target,args.width,args.solver,
                            endpoint=selector.endpoint,lag_constraint=selector.lag_constraint)
    assert guards==cuts['required_exterior_guards']
    built=time.monotonic();prefix=args.out.with_suffix('')
    metadata=dict(period=target['period'],search_width=args.width,width=args.width,
        clock=target['clock'],target_file=str(args.target.resolve()),
        selected_cut_scope=list(range(5)),required_exterior_guards=guards,
        solver=args.solver,variables=E.nv,clauses=E.nc,build_seconds=built-start,
        root_domain_filter=True,global_cut_selector=True,
        target_interfaces_sha256=hashlib.sha256(json.dumps(cuts,sort_keys=True).encode()).hexdigest(),
        source_sha256={str(path):source_hash(path) for path in
            (Path(__file__),Path(base.__file__),Path(args.target))})
    print(json.dumps(dict(event='built',**metadata)),flush=True)
    prefix.with_suffix('.build.json').write_text(json.dumps(metadata,indent=2)+'\n')
    # CaDiCaL195 supports conflict budgets but not the Python interrupt API.
    # Resume the same solver across short bounded calls, retaining learned clauses.
    result=None;budget=1000;chunks=[];deadline=built+args.seconds;last_report=built
    while result is None and time.monotonic()<deadline:
        E.S.conf_budget(budget);tick=time.monotonic()
        result=E.S.solve_limited()
        elapsed=time.monotonic()-tick
        chunks.append(dict(conflict_budget=budget,seconds=elapsed,status=result))
        now=time.monotonic()
        if now-last_report>=30 or result is not None:
            progress=dict(event='progress',seconds=now-built,chunks=len(chunks),statistics=E.S.accum_stats())
            prefix.with_suffix('.progress.json').write_text(json.dumps(progress,indent=2)+'\n')
            print(json.dumps(progress),flush=True);last_report=now
        budget=max(100,min(50000,int(budget*5/max(elapsed,0.01))))
    out=dict(metadata,status='sat' if result else 'unsat' if result is False else 'unknown',
             solve_seconds=time.monotonic()-built,statistics=E.S.accum_stats(),
             budget_chunks=chunks,validation='No mathematical conclusion from solver status alone.')
    if result:
        assignment=set(E.S.get_model());assignment.add(base.CT);assignment.discard(base.CF)
        selected=[j for j,lit in enumerate(selector.literals) if lit in assignment]
        assert len(selected)==1
        out['selected_cut']=selected[0]
        out['rows']=[[next(i for i,lit in enumerate(cell) if lit in assignment) for cell in row] for row in X]
        out['low']=[[int(lit in assignment) for lit in row] for row in L]
        out['high']=[[int(lit in assignment) for lit in row] for row in H]
        prefix.with_suffix('.raw.json').write_text(json.dumps(out,indent=2)+'\n')
        out=pad_to_original(out,target,cuts['interfaces'])
        lean,certificate=emit(out,target,'DecimalU5MultiCutCertificate')
        lean_path=prefix.with_suffix('.lean');lean_path.write_text(lean)
        out['lean_source']=str(lean_path);out['lean_status']=certificate
    args.out.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k not in ('rows','low','high','budget_chunks')}),flush=True)
    E.S.delete()


if __name__=='__main__':main()
