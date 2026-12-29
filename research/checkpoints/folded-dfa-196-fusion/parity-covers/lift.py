"""Search finite covers of a transition table with independent binary coordinates."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def canonical(table):
    order = [0]
    ids = {0: 0}
    rows = []
    tree = []
    for q in order:
        row = []
        for x,r in enumerate(table[q]):
            if r not in ids:
                ids[r] = len(order)
                order.append(r)
                tree.append((ids[q],x))
            row.append(ids[r])
        rows.append(tuple(row))
    return tuple(rows), tree


class CoverSearch:
    def __init__(self, table, bits):
        self.table, tree = canonical(table)
        self.bits = bits
        self.count = len(self.table)*19*bits
        self.cnf = []
        self.cuts = set()
        self.prefix = {'': (0, (0,)*bits)}
        self.differences = {}
        for q,x in tree:
            for j in range(bits):
                self.cnf.append((-self.edge(q,x,j),))

    def edge(self, q, x, j):
        return (19*q+x)*self.bits+j+1

    def xor(self, a, b):
        if a==b:
            return 0
        if not a or not b:
            return a or b
        pair = tuple(sorted((a,b)))
        if pair not in self.differences:
            self.count += 1
            c = self.count
            self.cnf.extend(((-a,-b,-c),(a,b,-c),(a,-b,c),(-a,b,c)))
            self.differences[pair] = c
        return self.differences[pair]

    def at(self, prefix):
        if prefix not in self.prefix:
            q, digits = self.at(prefix[:-1])
            x = ord(prefix[-1])-97
            new = tuple(self.xor(d,self.edge(q,x,j)) for j,d in enumerate(digits))
            self.prefix[prefix] = (self.table[q][x],new)
        return self.prefix[prefix]

    def path(self, t, words, actual):
        u = actual[t]
        pairs = set()
        for v in words:
            assert u[-1]==v[-1]
            p,q = u[:-1],v[:-1]
            while p and q and p[-1]==q[-1]:
                p,q = p[:-1],q[:-1]
            if p!=q:
                pairs.add(tuple(sorted((p,q))))
            u = fold(step(ordinary(v)))
        pal = str(step(ordinary(words[-1])))
        assert pal==pal[::-1] and pairs
        flags = set()
        for p,q in sorted(pairs):
            a,d = self.at(p)
            b,e = self.at(q)
            if a!=b:
                return False
            flags.update(x for c,f in zip(d,e) if (x:=self.xor(c,f)))
        clause = tuple(sorted(flags))
        if clause in self.cuts:
            return False
        self.cuts.add(clause)
        self.cnf.append(clause)
        return True

    def solve(self, solver, dimacs, seed, timeout):
        data = ('p cnf %d %d\n' % (self.count,len(self.cnf)) +
                ''.join(' '.join(map(str,clause))+' 0\n' for clause in self.cnf)).encode()
        dimacs.write_bytes(data)
        digest = hashlib.sha256(data).hexdigest()
        job = subprocess.run([solver,'-q','-t',str(timeout),'--seed='+str(seed),str(dimacs)],
                             text=True,capture_output=True)
        if job.returncode != 10:
            status = {20:'UNSAT',0:'UNKNOWN'}.get(job.returncode,'PROCESS_FAILURE')
            return status,digest,None
        true = {int(x) for line in job.stdout.splitlines() if line.startswith('v ')
                for x in line[2:].split() if int(x)>0}
        values = tuple(sum(1<<j for j in range(self.bits) if self.edge(q,x,j) in true)
                   for q in range(len(self.table)) for x in range(19))
        width = 1<<self.bits
        rows = [[width*r + (tag ^ values[19*q+x]) for x,r in enumerate(row)]
                for q,row in enumerate(self.table) for tag in range(width)]
        block = tuple(-x if x in true else x for x in range(1,len(values)*self.bits+1))
        assert block
        self.cnf.append(block)
        return 'MODEL',digest,(canonical(rows)[0],values)


def rows(report):
    head,*lines = report.splitlines()
    for line in lines:
        mode,t,score,*path = line.split()
        assert mode in {'edges','symbols'}
        assert int(score)==(len(path)-1 if mode=='edges' else sum(map(len,path)))
        yield int(t),path


def orbit():
    n=196
    terms=[]
    for _ in range(126):
        terms.append(fold(n))
        n=step(n)
    return terms


def search(args):
    roots=[Path(folder) for folder in args.history]
    parents = sorted({f for root in roots for f in root.glob('*/*.json')})
    prior = [(f,table) for f in parents if (table:=json.loads(f.read_text()).get("transition")) is not None]
    known = {canonical(table)[0] for _,table in prior}
    actual = orbit()
    checker = str(Path(args.native).resolve())
    source = Path(args.parent)
    root_cfg = json.loads(source.read_text())
    cover = CoverSearch(root_cfg['transition'],args.bits)
    out = Path(args.output)
    out.mkdir(parents=True,exist_ok=True)
    for f,_ in prior:
        report = f.with_suffix('.quotient')
        if report.exists():
            for t,path in rows(report.read_text()):
                cover.path(t,path,actual)
    print('parent states',len(cover.table),'bits',args.bits,'prior cuts',len(cover.cuts),flush=True)
    for i in range(args.rounds):
        result,digest,model = cover.solve(args.cadical,out/'next.cnf',args.seed+i,args.seconds)
        print('round',i,'variables',cover.count,'clauses',len(cover.cnf)-(model is not None),
              'cnf',digest,result,flush=True)
        if model is None:
            return
        table,values = model
        if table in known:
            print('duplicate cover skipped',flush=True)
            continue
        known.add(table)
        payload = [str(len(table))]+['0 '+' '.join(map(str,row)) for row in table]
        report = subprocess.run([checker,'1500000','125'],input='\n'.join(payload)+'\n',
                                text=True,check=True,capture_output=True).stdout
        entry = dict(transition=table,voltage=values)
        dst=out/f'{i:03}'
        dst.with_suffix('.json').write_text(json.dumps(entry,separators=(',',':'))+'\n')
        dst.with_suffix('.quotient').write_text(report)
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
            learned += cover.path(t,path,actual)
        assert learned
        print('path reports',len(lines),'new cuts',learned,flush=True)
    print('ROUND_LIMIT',flush=True)


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    for key in ('library','parent','native','cadical','output'):
        parser.add_argument(key)
    for key in ('bits','rounds','seed','seconds'):
        parser.add_argument(key,type=int)
    parser.add_argument('history',nargs='+')
    args=parser.parse_args()
    sys.path.insert(0,args.library)
    from audit_models import fold,ordinary,run,step
    search(args)
