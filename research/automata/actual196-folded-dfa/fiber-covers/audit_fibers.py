"""Replay each refutation with decimal integers and reconstruct each exact CNF."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from permutation_cover import PermutationCover


def parity_table(cover, voltage, canonical):
    width=1<<cover.bits
    assert len(voltage)==19*len(cover.table)
    assert all(type(tag) is int and 0<=tag<width for tag in voltage)
    return canonical([[width*r+(tag^voltage[19*q+x]) for x,r in enumerate(row)]
                      for q,row in enumerate(cover.table) for tag in range(width)])[0]


def parity_dimacs(cover):
    clauses=''.join(' '.join(map(str,c))+' 0\n' for c in cover.cnf)
    return ('p cnf %d %d\n' % (cover.count,len(cover.cnf))+clauses).encode()


def audit(args):
    sys.path.insert(0,args.library)
    sys.path.insert(0,args.previous)
    from audit_models import fold,ordinary,run,step
    import lift
    from lift import canonical,rows
    lift.fold,lift.ordinary,lift.step=fold,ordinary,step
    actual=lift.orbit()
    directory=Path(args.archive)
    trials=json.loads((directory/'trials.json').read_text())
    prior={}
    for root in args.history:
        for p in sorted(Path(root).glob('*/*.json')):
            table=json.loads(p.read_text()).get('transition')
            if table is None:
                continue
            prior[p]=canonical(table)[0]
    previous=set(prior.values())
    known=set(previous)
    totals=Counter()
    for trial in trials:
        name,mode=trial['name'],trial['mode']
        parent_key=Path(args.history[0])/(trial['parent']+'.json')
        parent=prior[parent_key]
        logs=(directory/(name+'.log')).read_text().splitlines()
        hashes={int(tokens[1]):(tokens[7],tokens[8])
                for line in logs if line.startswith('round ') if (tokens:=line.split())}
        if mode=='parity':
            cover=lift.CoverSearch(parent,2)
            add=cover.path
            formula=lambda: parity_dimacs(cover)
        else:
            cover=PermutationCover(parent,mode,canonical,fold,ordinary,step)
            add=cover.exclude_path
            formula=cover.dimacs
        for p in prior:
            report=p.with_suffix('.quotient')
            if report.is_file():
                for t,path in rows(report.read_text()):
                    add(t,path,actual)
        saved=directory/name
        for i,(digest,result) in sorted(hashes.items()):
            assert hashlib.sha256(formula()).hexdigest()==digest,(name,i)
            if result!='MODEL':
                assert result in {'UNKNOWN','UNSAT','PROCESS_FAILURE'} and i==max(hashes)
                continue
            f=saved/f'{i:03}.json'
            skip=f.with_suffix('.skip')
            if skip.is_file():
                assert mode!='parity' and not f.exists()
                choices=json.loads(skip.read_text())
                table=cover.lift(choices,canonical)
                assert table in known
                cover.exclude_assignment(choices)
                totals[name,'skips']+=1
                continue
            data=json.loads(f.read_text())
            if mode=='parity':
                voltage=data['voltage']
                table=parity_table(cover,voltage,canonical)
                cover.cnf.append(tuple(-cover.edge(q,x,j) if voltage[19*q+x]&(1<<j)
                                       else cover.edge(q,x,j)
                                       for q in range(len(cover.table)) for x in range(19) for j in range(cover.bits)))
            else:
                choices=data.get('choice',data.get('permutation'))
                assert len(choices)==19*len(cover.base)
                assert all(type(i) is int and 0<=i<len(cover.maps) for i in choices)
                table=cover.lift(choices,canonical)
                cover.exclude_assignment(choices)
            assert table==tuple(map(tuple,data['transition'])) and table not in known,(name,i)
            known.add(table)
            report=f.with_suffix('.quotient').read_text()
            head,*lines=report.splitlines()
            assert head.endswith('complete 1'),f
            if args.native:
                payload=[str(len(table))]+['0 '+' '.join(map(str,row)) for row in table]
                replay=subprocess.run([str(Path(args.native).resolve()),'1500000','125'],check=True,
                                      text=True,capture_output=True,input='\n'.join(payload)+'\n')
                assert replay.stdout==report,f
            for t,path in rows(report):
                u=actual[t]
                for w in path:
                    assert run(table,u)==run(table,w),f
                    u=fold(step(ordinary(w)))
                v=str(step(ordinary(path[-1])))
                assert v==v[::-1],f
                add(t,path,actual)
            assert lines
            totals[name,'models']+=1
            totals[name,'paths']+=len(lines)
        assert len(list(saved.glob('*.json')))==totals[name,'models']
        print(name,'stop',logs[-1],flush=True)
    print('Trials:',sorted(totals.items()))
    print('PASS:',len(known)-len(previous),'new distinct tables;',
          sum(n for (_,k),n in totals.items() if k=='paths'),'arithmetic paths.')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for x in ('library','previous','archive'):
        parser.add_argument(x)
    parser.add_argument('history',nargs='+')
    parser.add_argument('--native')
    audit(parser.parse_args())
