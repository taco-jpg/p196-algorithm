"""Search new labeled transition tables. Learn Horn implications with the last edge free."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import zlib

import discover

HERE = Path(__file__).resolve().parent
for package in ('power-refinement', 'parity-covers', 'letter-covers'):
    sys.path.insert(0, str(HERE.parent/package))
from audit_models import fold, ordinary, run, step
from lift import canonical, rows
from letter_cover import check_native, verify_path

actual = []
n = 196
for _ in range(126):
    actual.append(fold(n))
    n = step(n)
assert actual[0] == 'hK'


def hash_bytes(data):
    return hashlib.sha256(data).hexdigest()


def names(extra):
    seeds = discover.plan['m_la']['basis'] + ['l','fc'] + extra
    return sorted({w[:i] for w in seeds for i in range(len(w)+1)}, key=lambda w:(len(w),w))


def sparse_names(label):
    # One still open 49-state branch. All prefix choices are traced to its basis.
    from frontier import roots, next_layer
    layer=list(roots())
    for file in ('next-state.json','further.json','third.json','fourth.json'):
        branches=next_layer(layer)
        data=json.loads((HERE/file).read_text())['trees']
        layer=[(k,data[k],b,e) for k,(b,e) in branches.items()]
    (tree,basis,env),=((tree,b,e) for k,tree,b,e in layer if k==label)
    assert tree is None and not env and basis[0]=='' and len(set(basis))==len(basis)
    return basis


def route_names(formula,reps):
    # Some proper prefixes have no prescribed name. Their possible states
    # must agree with a single shared deterministic transition table.
    required=sorted({w[:i] for w in reps for i in range(len(w)+1)},key=lambda p:(len(p),p))
    access={}
    for w in required:
        if w in reps:
            target=formula.var()
            formula.add(target)
            access[w]={reps.index(w):target}
        else:
            access[w]={i:formula.var() for i in range(len(reps))}
            formula.add(*access[w].values())
            for i in access[w]:
                for j in range(i):
                    formula.add(-access[w][i],-access[w][j])
        if w:
            x=ord(w[-1])-97
            for i,v in access[w[:-1]].items():
                for j,edge in formula.edges[i,x].items():
                    if j in access[w]:
                        formula.add(-v,-edge,access[w][j])
                    else:
                        formula.add(-v,-edge)


def monitor(p):
    if not p:
        return 0
    if p[0]=='a':
        return None
    if max(p)<='j':
        return 1
    if p[0]=='l' and set(p)<={'a','l'}:
        return 2
    return 3


def two_steps(dfa,extra,check_growth,typed):
    # The projected transition system is used only to propose candidates.
    lines = dfa.read_text().splitlines()
    table = [list(map(int,row.split())) for row in lines[1:]]
    assert len(table)==int(lines[0])==36 and all(len(row)==20 for row in table)
    def state(w):
        i = 0
        for c in w:
            i = table[i][ord(c)-96]
        return i
    if check_growth:
        pool = names([])
        start = len(pool)
        for p in pool:
            for c in 'abcdefghijklmnopqrs':
                w = p+c
                if w in pool:
                    continue
                if not any(state(q)==state(w) and (not typed or monitor(w)==monitor(q))
                           and discover.walk(((w,q),),480,45) is None
                           for q in pool):
                    pool.append(w)
                    assert len(pool)<=92
        assert extra==pool[start:]
    assert len(set(map(state,names(extra))))==36
    return state, [table[state(q)][0] for q in names(extra)]


def domains(reps,typed,projection):
    # An edge from p on x to q would make px and q interchangeable.
    data = {}
    for p in reps:
        for c in 'abcdefghijklmnopqrs':
            word = p+c
            if word in reps:
                data[word] = [reps.index(word)]
            else:
                data[word] = [j for j,q in enumerate(reps) if
                              (projection is None or projection(word)==projection(q))
                              and discover.walk(((word,q),),480,45) is None]
            if typed and monitor(word) is not None:
                data[word] = [j for j in data[word] if monitor(reps[j])==monitor(word)]
            assert data[word], word
    return data


class Formula:
    def __init__(self, reps, allowed):
        self.n = 0
        self.clauses = []
        self.labels = {}
        self.bindings = set()
        self.implications = set()
        self.edges = {}
        self.accept = {}
        self.k = len(reps)
        states = range(self.k)
        for i,p in enumerate(reps):
            for x in range(19):
                dest = allowed[p+chr(97+x)]
                assert dest and dest == sorted(set(dest)) and all(j in states for j in dest)
                e = {j:self.var() for j in dest}
                self.edges[i,x] = e
                # Sequential at-most-one and a positive clause.
                self.add(*e.values())
                prev = None
                for j,v in e.items():
                    if prev is not None:
                        self.add(-prev,-v)
                    if j != dest[-1]:
                        before = self.var()
                        self.add(-v,before)
                        if prev is not None:
                            self.add(-prev,before)
                        prev = before

        # The two noninitial monitor classes. The third, safe class can be discarded.
        small = [self.var() for i in states]
        carry = [self.var() for i in states]
        for i in states:
            for z in range(11):
                v = self.accept[i,z] = self.var()
                if z <= 5:
                    self.add(-small[i],-v)
                if z <= 1:
                    self.add(-carry[i],-v)
                if i == 0 and 2 <= z <= 5:
                    self.add(-v)
            for x in range(19):
                for j,v in self.edges[i,x].items():
                    if i == 0 and 1 <= x <= 9:
                        self.add(-v,small[j])
                    if i == 0 and x == 11:
                        self.add(-v,carry[j])
                    if x <= 9:
                        self.add(-small[i],-v,small[j])
                    if x in (0,11):
                        self.add(-carry[i],-v,carry[j])
        # Literal seed and all actual words already named by the tree.
        for w in actual:
            if w[:-1] in reps:
                self.add(self.accept[reps.index(w[:-1]),ord(w[-1])-65])
        assert 'h' in reps

    def var(self):
        self.n += 1
        return self.n

    def add(self,*clause):
        self.clauses.append(clause)

    def bind(self,table,word):
        """Link a word variable to its cell under guards on proper prefixes only."""
        if word not in self.labels:
            self.labels[word] = self.var()
        label = self.labels[word]
        z = ord(word[-1])-65
        state = 0
        guards = set()
        for c in word[:-2]:
            x = ord(c)-97
            edge = self.edges[state,x]
            state = table[state][x]
            if len(edge)>1:
                guards.add(-edge[state])
        guard = tuple(sorted(guards))
        key = word,guard,state
        if key not in self.bindings:
            self.bindings.add(key)
            dest = {0:None} if len(word)==1 else self.edges[state,ord(word[-2])-97]
            for j,v in dest.items():
                g = guard if v is None else guard+(-v,)
                terminal = self.accept[j,z]
                self.add(*g,-label,terminal)
                self.add(*g,label,-terminal)
        return label

    def imply(self,*clause):
        if clause not in self.implications:
            self.implications.add(clause)
            self.add(*clause)

    def learn(self,table,t,path):
        verify_path(table,actual,t,path,(fold,ordinary,run,step))
        self.imply(self.bind(table,actual[t]))
        for w in path[:-1]:
            successor = fold(step(ordinary(w)))
            self.imply(-self.bind(table,w),self.bind(table,successor))
        # Its next decimal sum is a palindrome, checked by verify_path.
        self.imply(-self.bind(table,path[-1]))

    def dimacs(self):
        return ('p cnf %d %d\n' % (self.n,len(self.clauses)) +
                ''.join(' '.join(map(str,c))+' 0\n' for c in self.clauses)).encode()

    def extract(self,assignment):
        assert len(assignment) == self.n+1 and set(assignment) <= {0,1}
        assert all(any(assignment[abs(v)] == (v>0) for v in c) for c in self.clauses)
        table = [[None]*19 for _ in range(self.k)]
        for (i,x),edge in self.edges.items():
            table[i][x], = (j for j,v in edge.items() if assignment[v])
        return table

    def skip(self,table):
        self.add(*(-edge[table[i][x]] for (i,x),edge in self.edges.items() if len(edge)>1))


def solve(solver,work,data,n,seed,seconds):
    cnf = work/'next.cnf'
    cnf.write_bytes(data)
    job = subprocess.run([solver,'-q','-t',str(seconds),'--seed='+str(seed),str(cnf)],
                         capture_output=True,text=True)
    if job.returncode in (0,20):
        return ('UNKNOWN' if job.returncode==0 else 'UNSAT'), None
    assert job.returncode==10,job.stderr
    a = bytearray(n+1)
    for line in job.stdout.splitlines():
        if line.startswith('v '):
            for v in map(int,line[2:].split()):
                if v>0:
                    a[v]=1
    return 'MODEL',bytes(a)


def encode(obj):
    return json.dumps(obj,separators=(',',':'))+'\n'


def process(args):
    trial = Path(args.trial)
    config = json.loads((trial/'config.json').read_text())
    reps = sparse_names(config['branch']) if 'branch' in config else names(config['extra'])
    assert len(reps)==config['states']
    out = trial/'models'
    out.mkdir(exist_ok=True)
    domain_file = trial/'domains.json'
    if args.shared:
        discover.initialize(args.shared)
    projection = masks = None
    if config.get('two'):
        projection,masks=two_steps(HERE/'trie-two/filter2.dfa',config['extra'],
                                   bool(args.shared),config.get('typed',False))
    if args.shared:
        data = encode(domains(reps,config.get('typed',False),projection))
        if domain_file.exists():
            assert domain_file.read_text()==data
        else:
            domain_file.write_text(data)
    allowed = json.loads(domain_file.read_text())
    formula = Formula(reps,allowed)
    if 'branch' in config:
        route_names(formula,reps)
    if masks is not None:
        for (i,z),v in formula.accept.items():
            if not (masks[i]>>z)&1:
                formula.add(-v)
    known = set()
    for root in args.history:
        for p in sorted(Path(root).glob('*/*.json')):
            table = json.loads(p.read_text()).get('transition')
            if table is not None:
                known.add(canonical(table)[0])
    print('states',len(reps),'initial domains',sum(map(len,allowed.values())),
          'known',len(known),flush=True)
    models = paths = 0
    assert args.additional>=0 and (args.mode=='search' or not args.additional)
    for i in range(config['rounds']+args.additional):
        fname = out/f'{i:03}.json'
        data = formula.dimacs()
        digest = hash_bytes(data)
        if not fname.exists() and args.mode=='resume':
            (Path(args.work)/'next.cnf').write_bytes(data)
            print('ready',i,digest)
            return
        if not fname.exists() and args.mode=='search':
            status,assignment = solve(args.solver,Path(args.work),data,formula.n,
                                      config['seed']+i,config['seconds'])
            if status!='MODEL':
                print(status,i,digest,flush=True)
                return
            table = formula.extract(assignment)
            record = dict(cnf=digest,transition=table,
                          assignment=base64.b64encode(zlib.compress(assignment,9)).decode())
            if canonical(table)[0] in known:
                record['skip']=True
            else:
                report = check_native(args.native,table)
                fname.with_suffix('.quotient').write_text(report)
            fname.write_text(encode(record))
        else:
            record = json.loads(fname.read_text())
            assert record['cnf']==digest
            table = formula.extract(zlib.decompress(base64.b64decode(record['assignment'])))
            assert table==record['transition']
            if not record.get('skip'):
                report = fname.with_suffix('.quotient').read_text()
                if args.native and args.mode=='replay':
                    assert check_native(args.native,table)==report
        key = canonical(table)[0]
        assert all(run(table,w+'A')[0]==i for i,w in enumerate(reps))
        assert len(key)==len(reps)
        if record.get('skip'):
            assert key in known
            formula.skip(table)
            continue
        assert key not in known
        known.add(key)
        header,first,*_ = report.splitlines()
        if first in ('INCOMPLETE','EXACT_COMPLETION'):
            print(first,i,flush=True)
            return
        assert header.endswith('complete 1')
        models += 1
        before = len(formula.clauses)
        for t,path in rows(report):
            formula.learn(table,t,path)
            paths += 1
        assert len(formula.clauses)>before
        print(i,digest,header,'bindings',len(formula.bindings),'implications',
              len(formula.implications),flush=True)
    final = formula.dimacs()
    (Path(args.work)/'next.cnf').write_bytes(final)
    print('models',models,'paths',paths,'next',formula.n,len(formula.clauses),hash_bytes(final))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',choices=['search','replay','resume'])
    parser.add_argument('trial')
    parser.add_argument('work')
    parser.add_argument('history',nargs='+')
    parser.add_argument('--native')
    parser.add_argument('--shared')
    parser.add_argument('--solver')
    parser.add_argument('--additional',type=int,default=0)
    process(parser.parse_args())
