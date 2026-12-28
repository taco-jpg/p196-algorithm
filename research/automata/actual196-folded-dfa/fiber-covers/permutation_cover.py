"""Synthesize three-sheet folded-DFA covers with per-edge permutations."""
import argparse
import hashlib
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
import sys

PERMS = tuple(permutations(range(3)))
ROTATIONS = (3, 4)
REFLECTIONS = (1, 2, 5)
RESETS = tuple(m for m in product(range(3), repeat=3) if len(set(m)) < 3)


class PermutationCover:
    def __init__(self, table, mode, canonical, fold, ordinary, step):
        self.base, tree = canonical(table)
        self.arithmetic = fold, ordinary, step
        self.maps = PERMS + RESETS if mode == 'reset' else PERMS
        self.n = len(self.base) * 19 * len(self.maps)
        self.cnf = []
        self.prefix = {'': (0, self.one_hot(3))}
        self.add(self.prefix[''][1][0])
        self.cuts = set()
        self.separation = {}
        for q in range(len(self.base)):
            for x in range(19):
                edge = self.edge(q, x)
                self.exactly_one(edge)
                if mode == 'cyclic':
                    for j in REFLECTIONS:
                        self.add(-edge[j])
        for q, x in tree:
            self.add(self.edge(q, x)[0])
        if mode in ('mixed','reset'):
            second = REFLECTIONS if mode == 'mixed' else tuple(range(len(PERMS),len(self.maps)))
            for indices in (ROTATIONS, second):
                self.add(*(self.edge(q, x)[i] for q in range(len(self.base))
                           for x in range(19) for i in indices))

    def add(self, *clause):
        self.cnf.append(tuple(clause))

    def exactly_one(self, row):
        self.add(*row)
        for a,b in combinations(row, 2):
            self.add(-a,-b)

    def one_hot(self, width):
        row = tuple(range(self.n+1,self.n+width+1))
        self.n += width
        self.exactly_one(row)
        return row

    def edge(self, q, x):
        first = len(self.maps)*(19*q+x)+1
        return tuple(range(first,first+len(self.maps)))

    def at(self, w):
        if w not in self.prefix:
            q, before = self.at(w[:-1])
            x = ord(w[-1])-97
            after = self.one_hot(3)
            for perm, choice in zip(self.maps,self.edge(q,x)):
                for j,k in enumerate(perm):
                    self.add(-before[j],-choice,after[k])
            self.prefix[w]=(self.base[q][x],after)
        return self.prefix[w]

    def different(self, a, b):
        key=tuple(sorted((a,b)))
        if key not in self.separation:
            self.n+=1
            z=self.n
            for x,y in zip(a,b):
                self.add(-z,-x,-y)
            self.separation[key]=z
        return self.separation[key]

    def exclude_path(self, t, words, orbit):
        fold,ordinary,step=self.arithmetic
        u=orbit[t]
        pairs=set()
        for w in words:
            assert u[-1]==w[-1]
            a,b=u[:-1],w[:-1]
            while a and b and a[-1]==b[-1]:
                a,b=a[:-1],b[:-1]
            if a!=b:
                pairs.add(tuple(sorted((a,b))))
            u=fold(step(ordinary(w)))
        v=str(step(ordinary(words[-1])))
        assert v==v[::-1] and pairs
        flags=[]
        for a,b in sorted(pairs):
            p,x=self.at(a)
            q,y=self.at(b)
            if p!=q:
                return False
            flags.append(self.different(x,y))
        key=tuple(sorted(set(flags)))
        if key in self.cuts:
            return False
        self.cuts.add(key)
        self.add(*key)
        return True

    def dimacs(self):
        return ('p cnf %d %d\n' % (self.n,len(self.cnf)) +
                ''.join(' '.join(map(str,c))+' 0\n' for c in self.cnf)).encode()

    def lift(self, choices, canonical):
        rows=[[3*r + self.maps[choices[19*q+x]][tag] for x,r in enumerate(row)]
              for q,row in enumerate(self.base) for tag in range(3)]
        return canonical(rows)[0]

    def exclude_assignment(self, choices):
        self.add(*(-self.edge(q,x)[choices[19*q+x]]
                   for q in range(len(self.base)) for x in range(19)))


def search(args):
    sys.path.insert(0,args.library)
    sys.path.insert(0,args.previous)
    from audit_models import fold,ordinary,run,step
    from lift import canonical,rows
    actual=[]
    n=196
    for _ in range(126):
        actual.append(fold(n))
        n=step(n)
    parent=json.loads(Path(args.parent).read_text())['transition']
    cover=PermutationCover(parent,args.mode,canonical,fold,ordinary,step)
    known=set()
    for root in args.history:
        for f in sorted(Path(root).glob('*/*.json')):
            table=json.loads(f.read_text()).get('transition')
            if table is None:
                continue
            known.add(canonical(table)[0])
            report=f.with_suffix('.quotient')
            if report.exists():
                for t,path in rows(report.read_text()):
                    cover.exclude_path(t,path,actual)
    out=Path(args.output)
    out.mkdir(parents=True,exist_ok=True)
    solver=str(Path(args.cadical).resolve())
    native=str(Path(args.native).resolve())
    print('parent states',len(cover.base),'mode',args.mode,'inherited cuts',len(cover.cuts),flush=True)
    for i in range(args.rounds):
        data=cover.dimacs()
        file=out/'next.cnf'
        file.write_bytes(data)
        job=subprocess.run([solver,'-q','-t',str(args.seconds),'--seed='+str(args.seed+i),str(file)],
                           capture_output=True,text=True)
        result={0:'UNKNOWN',10:'MODEL',20:'UNSAT'}.get(job.returncode,'PROCESS_FAILURE')
        print('round',i,'variables',cover.n,'clauses',len(cover.cnf),'cnf',hashlib.sha256(data).hexdigest(),result,flush=True)
        if result!='MODEL':
            return
        yes={int(x) for line in job.stdout.splitlines() if line.startswith('v ')
             for x in line[2:].split() if int(x)>0}
        choices=[]
        for q in range(len(cover.base)):
            for x in range(19):
                choice,=(j for j,a in enumerate(cover.edge(q,x)) if a in yes)
                choices.append(choice)
        cover.exclude_assignment(choices)
        table=cover.lift(choices,canonical)
        stem=out/f'{i:03}'
        if table in known:
            stem.with_suffix('.skip').write_text(json.dumps(choices,separators=(',',':'))+'\n')
            print('previous table skipped',flush=True)
            continue
        known.add(table)
        payload=[str(len(table))]+['0 '+' '.join(map(str,row)) for row in table]
        report=subprocess.run([native,'1500000','125'],input='\n'.join(payload)+'\n',
                              capture_output=True,text=True,check=True).stdout
        stem.with_suffix('.json').write_text(json.dumps(dict(transition=table,choice=choices),separators=(',',':'))+'\n')
        stem.with_suffix('.quotient').write_text(report)
        head,*lines=report.splitlines()
        print('states',len(table),head,flush=True)
        if lines[0] in {'EXACT_COMPLETION','INCOMPLETE'}:
            print(lines[0],flush=True)
            return
        learned=0
        for t,path in rows(report):
            u=actual[t]
            for w in path:
                assert run(table,u)==run(table,w)
                u=fold(step(ordinary(w)))
            learned+=cover.exclude_path(t,path,actual)
        assert learned
        print('paths',len(lines),'new cuts',learned,flush=True)
    print('ROUND_LIMIT',flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for key in ('library','previous','parent','native','cadical','output'):
        parser.add_argument(key)
    parser.add_argument('mode',choices=['mixed','cyclic','reset'])
    for key in ('rounds','seed','seconds'):
        parser.add_argument(key,type=int)
    parser.add_argument('history',nargs='+')
    search(parser.parse_args())
