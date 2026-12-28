"""Synthesize folded-DFA refinements whose tag map depends on the letter alone."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def cover_class(parent_type, permutations, merges):
    class LetterCover(parent_type):
        def __init__(self, table, mode, canonical, fold, ordinary, step):
            self.base=canonical(table)[0]
            self.arithmetic=fold,ordinary,step
            self.maps=permutations if mode=='permutation' else permutations+merges
            self.n=19*len(self.maps)
            self.cnf=[]
            self.prefix={'':(0,self.one_hot(3))}
            self.add(self.prefix[''][1][0])
            self.cuts=set()
            self.witnesses={}
            self.separation={}
            for x in range(19):
                self.exactly_one(self.edge(0,x))

        def edge(self, _q, x):
            start=x*len(self.maps)+1
            return tuple(range(start,start+len(self.maps)))

        def lift(self, choices, canonical):
            return super().lift(choices*len(self.base),canonical)

        def exclude_assignment(self, choices):
            self.add(*(-self.edge(0,x)[choice] for x,choice in enumerate(choices)))

        def exclude_path(self, t, words, actual):
            fold,ordinary,step=self.arithmetic
            u=actual[t]
            pairs=set()
            for w in words:
                assert u[-1]==w[-1]
                a,b=u[:-1],w[:-1]
                if a!=b:
                    pairs.add(tuple(sorted((a,b))))
                u=fold(step(ordinary(w)))
            v=str(step(ordinary(words[-1])))
            assert pairs and v==v[::-1]
            flags=set()
            for a,b in sorted(pairs):
                p,x=self.at(a)
                q,y=self.at(b)
                if p!=q:
                    return False
                flags.add(self.different(x,y))
            key=tuple(sorted(flags))
            if key in self.cuts:
                return False
            self.cuts.add(key)
            self.add(*key)
            self.witnesses[len(self.cnf)]=(t,words)
            return True
    return LetterCover


def setup(args):
    sys.path.insert(0,args.library)
    sys.path.insert(0,args.parity)
    sys.path.insert(0,args.fibers)
    from audit_models import fold,ordinary,run,step
    from lift import canonical,rows
    from permutation_cover import PERMS,RESETS,PermutationCover
    arithmetic=fold,ordinary,run,step
    actual=[]
    integer=196
    for _ in range(126):
        actual.append(fold(integer))
        integer=step(integer)
    parent=json.loads(Path(args.parent).read_text())['transition']
    cover=cover_class(PermutationCover,PERMS,RESETS)(parent,args.mode,canonical,fold,ordinary,step)
    known=set()
    for root in args.history:
        for f in sorted(Path(root).glob('*/*.json')):
            transition=json.loads(f.read_text()).get('transition')
            if transition is None:
                continue
            known.add(canonical(transition)[0])
            report=f.with_suffix('.quotient')
            if report.is_file():
                for t,path in rows(report.read_text()):
                    cover.exclude_path(t,path,actual)
    return cover,actual,known,canonical,rows,arithmetic


def verify_path(table, actual, t, words, arithmetic):
    fold,ordinary,run,step=arithmetic
    u=actual[t]
    for w in words:
        assert run(table,u)==run(table,w)
        u=fold(step(ordinary(w)))
    v=str(step(ordinary(words[-1])))
    assert v==v[::-1]


def check_native(native, table):
    payload=[str(len(table))]+['0 '+' '.join(map(str,row)) for row in table]
    return subprocess.run([native,'1500000','125'],input='\n'.join(payload)+'\n',
                          capture_output=True,text=True,check=True).stdout


def search(args):
    cover,actual,known,canonical,rows,arithmetic=setup(args)
    out=Path(args.output)
    out.mkdir(parents=True,exist_ok=True)
    solver=str(Path(args.cadical).resolve())
    native=str(Path(args.native).resolve())
    print('base states',len(cover.base),'mode',args.mode,'inherited cuts',len(cover.cuts),flush=True)
    for i in range(args.rounds):
        data=cover.dimacs()
        formula=out/'next.cnf'
        formula.write_bytes(data)
        job=subprocess.run([solver,'-q','-t',str(args.seconds),'--seed='+str(args.seed+i),str(formula)],
                           capture_output=True,text=True)
        status={0:'UNKNOWN',10:'MODEL',20:'UNSAT'}.get(job.returncode,'PROCESS_FAILURE')
        print('round',i,'variables',cover.n,'clauses',len(cover.cnf),'cnf',
              hashlib.sha256(data).hexdigest(),status,flush=True)
        if status!='MODEL':
            return
        selected={int(x) for line in job.stdout.splitlines() if line.startswith('v ')
                  for x in line[2:].split() if int(x)>0}
        choices=[]
        for x in range(19):
            j,=(j for j,var in enumerate(cover.edge(0,x)) if var in selected)
            choices.append(j)
        cover.exclude_assignment(choices)
        table=cover.lift(choices,canonical)
        stem=out/f'{i:03}'
        data={'choice':choices}
        if table in known:
            stem.with_suffix('.skip').write_text(json.dumps(data,separators=(',',':'))+'\n')
            print('previous table skipped',flush=True)
            continue
        known.add(table)
        data['transition']=table
        stem.with_suffix('.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
        report=check_native(native,table)
        stem.with_suffix('.quotient').write_text(report)
        head,*lines=report.splitlines()
        print('states',len(table),head,flush=True)
        if lines[0] in {'EXACT_COMPLETION','INCOMPLETE'}:
            print(lines[0],flush=True)
            return
        learned=0
        for t,path in rows(report):
            verify_path(table,actual,t,path,arithmetic)
            learned+=cover.exclude_path(t,path,actual)
        assert learned
        print('paths',len(lines),'new cuts',learned,flush=True)
    print('ROUND_LIMIT',flush=True)


def common(parser):
    for key in ('library','parity','fibers','parent'):
        parser.add_argument(key)
    parser.add_argument('mode',choices=['permutation','function'])


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    common(parser)
    for key in ('native','cadical','output'):
        parser.add_argument(key)
    for key in ('rounds','seed','seconds'):
        parser.add_argument(key,type=int)
    parser.add_argument('history',nargs='+')
    search(parser.parse_args())
