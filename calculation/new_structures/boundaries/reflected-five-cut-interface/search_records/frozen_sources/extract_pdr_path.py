#!/usr/bin/env python3
"""Recover a concrete physical path from ground interfaces in a SAT proof.

Proof-order assumptions are deliberately unnecessary: each accepted edge is
reconstructed and checked using ordinary integer decimal arithmetic. A full
Lean cycle check remains required before making a Lychrel claim.
"""
import argparse
from collections import deque
import json
from pathlib import Path

from column_pdr import recover_column


def physical_model(data):
    if data.get('status') != 'sat':
        raise ValueError('A SAT record is required.')
    T=data['period'];clock=list(map(int,data['clock']))
    if T<=0 or len(clock)!=T or any(g not in (0,1) for g in clock):
        raise ValueError('Invalid temporal clock.')
    growth=[t for t,g in enumerate(clock) if g]
    safety=data.get('safety_phases',[]);nf=len(safety)
    if len(set(safety))!=nf or any(t not in range(T) or clock[t] for t in safety):
        raise ValueError('Invalid safety phase list.')
    root=tuple(data['root']+[False]+([0] if nf else []))
    goal=tuple(data['target']+[True]+([(1<<nf)-1] if nf else []))
    expected=(0,sum(1<<t for t in growth),sum(1<<(4*j) for j in range(len(growth))))
    if root[:3]!=expected:
        raise ValueError('The saved root is not the physical exterior boundary.')
    states=list(dict.fromkeys([root]+[tuple(s) for s in data['ground_interfaces']]+[goal]))
    for s in states:
        if len(s)!=4+bool(nf) or type(s[3]) is not bool:
            raise ValueError('Malformed interface state.')
        for k,bits in [(0,T),(1,T),(2,4*len(growth))]+([(4,nf)] if nf else []):
            if type(s[k]) is not int or not 0<=s[k]<1<<bits:
                raise ValueError('Packed state exceeds its declared width.')
    todo=deque([root]);previous={root:None};columns={}
    while todo and goal not in previous:
        source=todo.popleft()
        for target in states:
            if target in previous or not target[3]:continue
            values=recover_column(source,target,T,first=not source[3],clock=clock,safety_phases=safety)
            if values is None:continue
            previous[target]=source;columns[target]=values;todo.append(target)
            if target==goal:break
    if goal not in previous:
        raise ValueError('Ground proof interfaces did not yield a complete physical path.')
    reverse=[goal]
    while reverse[-1]!=root:reverse.append(previous[reverse[-1]])
    path=reverse[::-1];K=len(path)-1
    if K<=0:raise ValueError('A positive exterior width is required.')
    out={k:v for k,v in data.items() if k not in ('statistics','ground_interfaces')}
    out['width']=K
    out['rows']=[[columns[path[i+1]][t] for i in range(K)] for t in range(T)]
    out['low']=[[(s[0]>>t)&1 for s in path] for t in range(T)]
    out['high']=[[(s[1]>>t)&1 for s in path] for t in range(T)]
    out['physical_interfaces']=[list(s) for s in path]
    out['original_equations_checked']=True
    out['extraction_status']='complete physical path; Lean cycle certificate still required'
    return out


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('model');parser.add_argument('--out',required=True)
    args=parser.parse_args()
    out=physical_model(json.loads(Path(args.model).read_text()))
    Path(args.out).write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:out[k] for k in ('period','width','extraction_status')}))


if __name__=='__main__':main()
