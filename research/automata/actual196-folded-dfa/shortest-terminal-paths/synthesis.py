"""Synthesize transitions and learn multiple independently traced cuts from shortest quotient paths."""
import argparse
import hashlib
import importlib.util
from itertools import combinations, product
import json
import os
from pathlib import Path
import sys
import subprocess

def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name,path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

def search(args):
    old = Path(args.previous).resolve()
    prior = Path(args.prior).resolve()
    images = Path(args.images).resolve()
    terminal_prior = Path(args.terminal_prior).resolve()
    ranks = json.loads((images/'selected.json').read_text())
    resume = [Path(path).resolve() for path in args.resume_quotient]
    native = Path(args.native).resolve()
    package = Path(args.package).resolve()
    out = Path(args.output).resolve()
    out.mkdir(parents=True,exist_ok=True)
    sys.path.insert(0,str(package))
    os.chdir(package)
    from refine import DeepSAT, an, blockcheck, closure, fold, orbit, run, safety, value
    previous = load_module('previous_synthesis',old/'synthesis.py')
    actual = orbit(125)
    k = args.states
    clauses = DeepSAT(k)
    conflicts = blockcheck('blocks.txt') | blockcheck('deepblocks.txt')
    clauses.setup(an,sorted(conflicts),[])
    if args.isolate_seed:
        seed_state = an.index('h')
        for q in range(k):
            for x in range(19):
                clauses.cl(-clauses.T[q][x][0])
                if (q,x)!=(0,7):
                    clauses.cl(-clauses.T[q][x][seed_state])
    evidence = {}
    constraints = set()
    def add(p,q):
        key = tuple(sorted((p,q)))
        if key in constraints:
            return False
        assert p!=q
        constraints.add(key)
        for a,b in zip(clauses.at(p),clauses.at(q)):
            clauses.cl(-a,-b)
        return True
    for p,q in previous.trace_constraints(old,actual,value,fold):
        add(p,q)
    for row in ranks:
        x = row['letter']
        assert all(p.endswith(chr(x+97)) for p in row['clique'])
        for (p,q),(t,d,rev) in zip(combinations(row['clique'],2), row['witnesses'], strict=True):
            a,b = (q,p) if rev else (p,q)
            u = actual[t]
            assert u.startswith(a) and len(u)>len(a)
            n = value(b+u[len(a):])
            for i in range(d+1):
                text = str(n)
                assert (text==text[::-1]) == (i==d)
                n += int(text[::-1])
            add(p,q)
    for w in actual[:args.positives]:
        clauses.cl(clauses.accepts(w))
    for x in range(18):
        src1,src2,dst = (clauses.one(k) for _ in range(3))
        for i in range(k):
            clauses.cl(-src1[i],-src2[i])
            for j in range(k):
                clauses.cl(-src1[i],-dst[j],clauses.T[i][x][j])
                clauses.cl(-src2[i],-dst[j],clauses.T[i][x][j])
    def distance(w, depth):
        n = value(w)
        for d in range(depth+1):
            s = str(n)
            if s == s[::-1]:
                return d
            n += int(s[::-1])
        return -1
    short_negative = {z: [] for z in 'ABCDEFGHIJK'}
    for n in (1, 2):
        for prefix in product('abcdefghijklmnopqrs', repeat=n):
            if prefix[0] == 'a':
                continue
            for z, found in short_negative.items():
                if len(found) == 10:
                    continue
                w = ''.join(prefix) + z
                if distance(w, 15) >= 0:
                    clauses.cl(-clauses.accepts(w))
                    found.append(w)
    print('short negative seeds',sum(map(len,short_negative.values())),flush=True)
    def record(t,d,w):
        u = actual[t]
        assert u[-1]==w[-1] and distance(w,d)==d
        p,q = u[:-1],w[:-1]
        while p and q and p[-1]==q[-1]:
            p,q = p[:-1],q[:-1]
        if add(p,q):
            evidence[tuple(sorted((p,q)))]=(t,d,w)
            return True
        return False
    for f in sorted((old/'models').glob('k*/*.refutation')):
        t,d,w = f.read_text().split()
        record(int(t),int(d),w)
    fresh = set()
    for f in sorted((prior/'models').glob('sparse*/*.cuts')) + sorted((images/'models').glob('k*/*.cuts')):
        for line in f.read_text().splitlines():
            t,d,w = line.split()
            fresh.add((int(t),int(d),w))
    selected = 0
    for t,d,w in sorted(fresh,key=lambda z:(len(actual[z[0]])+len(z[2]),z)):
        if record(t,d,w):
            selected += 1
        if selected==180:
            break
    historical = set()
    resumed_tables = [f for folder in resume for f in sorted(folder.glob('k*p*/*.json'))]
    for f in resumed_tables+list(Path('.').glob('*-*/*.json'))+list((old/'models').glob('k*/*.json'))+list((prior/'models').glob('sparse*/*.json'))+list((images/'models').glob('k*/*.json'))+list((terminal_prior/'models').glob('k*/*.json')):
        table = json.loads(f.read_text()).get('transition')
        if table is not None and len(table)==k:
            historical.add(tuple(map(tuple,table)))
    joint = []
    if args.load_joint:
        def leaves(node):
            if isinstance(node,list):
                yield node
            else:
                for branches in node.values():
                    for child in branches.values():
                        yield from leaves(child)
        plan = json.loads((prior/'plan.json').read_text())
        for case in plan.values():
            for t,moves,pal in leaves(case['tree']):
                u = actual[t]
                substitutions = set()
                for move in moves:
                    if move == ['F']:
                        u = fold(value(u))
                    else:
                        a,b = move
                        assert u.startswith(a)
                        u = b+u[len(a):]
                        assert a!=b
                        substitutions.add(tuple(sorted((a,b))))
                assert str(value(u)) == pal and pal == pal[::-1]
                joint.append(sorted(substitutions))
                disjuncts = []
                for a,b in sorted(substitutions):
                    bit,=clauses.vars(1)
                    for x,y in zip(clauses.at(a),clauses.at(b)):
                        clauses.cl(-bit,-x,-y)
                    disjuncts.append(bit)
                assert disjuncts
                clauses.cl(*disjuncts)
        print('checked simultaneous-substitution cuts',len(joint),flush=True)
    joint_seen = {tuple(cut) for cut in joint}
    def add_path(t, d, path, table=None):
        u = actual[t]
        used = set()
        for v in path:
            assert u[-1] == v[-1]
            if table is not None:
                assert run(table,u[:-1]) == run(table,v[:-1])
            p,q = u[:-1],v[:-1]
            while p and q and p[-1] == q[-1]:
                p,q = p[:-1],q[:-1]
            if p != q:
                used.add(tuple(sorted((p,q))))
            u = fold(value(v))
        assert used and distance(path[-1],d) == d
        if any(pair in constraints for pair in used):
            return False
        key = tuple(sorted(used))
        if key in joint_seen:
            return False
        joint_seen.add(key)
        joint.append(key)
        flags = []
        for p,q in key:
            bit, = clauses.vars(1)
            for a,b in zip(clauses.at(p),clauses.at(q)):
                clauses.cl(-bit,-a,-b)
            flags.append(bit)
        clauses.cl(*flags)
        return True
    inherited_paths = 0
    for f in sorted((terminal_prior/'models').glob('k*/*.terminal')):
        t,d,*path = f.read_text().splitlines()[0].split()
        assert int(t) >= 0
        inherited_paths += add_path(int(t),int(d),path)
    print('inherited terminal cuts',inherited_paths,flush=True)
    for f in resumed_tables:
        table = json.loads(f.read_text())['transition']
        _, *routes = f.with_suffix('.quotient').read_text().splitlines()
        for route in routes:
            kind,t,score,*path = route.split()
            assert kind in ('edges','symbols') and path
            add_path(int(t),0,path,table)
    if resume:
        print('joint cuts after replay',len(joint),flush=True)
    for table in sorted(historical):
        clauses.cl(*(-clauses.T[q][x][j] for q,row in enumerate(table) for x,j in enumerate(row)))
    (out/'inherited.log').write_text(''.join(f'{t} {d} {w}\n' for t,d,w in evidence.values()))
    print('states',k,'positives',args.positives,'direct inequalities',len(constraints),
          'inherited cuts',len(evidence),'old tables blocked',len(historical),flush=True)
    seen = set()
    for i in range(args.rounds):
        try:
            solved = clauses.solve(out,args.seconds,args.seed+i)
        except AssertionError as error:
            print('SOLVER_PROCESS_FAILURE',error,flush=True)
            return
        digest = hashlib.sha256((out/'next.cnf').read_bytes()).hexdigest()
        print('round',i,'vars',clauses.n,'clauses',clauses.count,'cnf',digest,
              solved if isinstance(solved,str) else 'MODEL',flush=True)
        if isinstance(solved,str):
            return
        table, terminal = solved
        key = tuple(map(tuple,table))
        assert key not in seen and key not in historical
        seen.add(key)
        assert safety(table,terminal) is None
        assert all(run(table,p)!=run(table,q) for p,q in constraints)
        assert all(any(run(table,p)!=run(table,q) for p,q in clause) for clause in joint)
        assert all(len({row[x] for row in table})<k for x in range(18))
        assert all(terminal[run(table,w[:-1])][ord(w[-1])-65] for w in actual[:args.positives])
        bad, reached = closure(table,terminal,args.batch)
        print('product states',reached,'failed implications',len(bad),flush=True)
        data = dict(transition=table,terminal=terminal,counterexamples=bad)
        (out/f'{i:03}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
        if not bad:
            print('ARITHMETIC CANDIDATE: still requires checked Lean rows and soundness',flush=True)
            return
        # Infer a new final assignment from the table alone. The saved SAT
        # masks are useful for comparison and never constrain this pass.
        lines = [str(k)] + ['0 '+' '.join(map(str,row)) for row in table]
        report = subprocess.run([str(native),'1000000',str(args.terminal_seeds)], input='\n'.join(lines)+'\n',
                                capture_output=True,text=True,check=True)
        (out/f'{i:03}.quotient').write_text(report.stdout)
        diagnostic, *paths = report.stdout.splitlines()
        print(diagnostic,flush=True)
        learned = 0
        for row in paths:
            if row in ('EXACT_COMPLETION','INCOMPLETE'):
                print(row,flush=True)
                return
            kind,t,score,*path = row.split()
            assert int(score) == (sum(map(len,path)) if kind == 'symbols' else len(path)-1)
            learned += add_path(int(t),0,path,table)
        assert learned
        for a,b in bad:
            assert fold(value(a))==b
            clauses.cl(-clauses.accepts(a),clauses.accepts(b))
        print('quotient paths',len(paths),'new joint cuts',learned,flush=True)
    print('ROUND_LIMIT',flush=True)

if __name__=='__main__':
    parser = argparse.ArgumentParser()
    for key in ('package','previous','prior','images','terminal_prior','native','output'):
        parser.add_argument(key)
    for key in ('states','rounds','seconds','seed','batch','positives','terminal_seeds','isolate_seed','load_joint'):
        parser.add_argument(key,type=int)
    parser.add_argument('--resume-quotient',action='append',default=[])
    search(parser.parse_args())
