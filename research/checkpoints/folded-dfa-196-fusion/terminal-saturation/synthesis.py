"""Synthesize transitions and learn disjunctive cuts from least terminal closure."""
import argparse
import hashlib
import importlib.util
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
    ranks = json.loads((images/'selected.json').read_text())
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
    from itertools import combinations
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
    for f in list(Path('.').glob('*-*/*.json'))+list((old/'models').glob('k*/*.json'))+list((prior/'models').glob('sparse*/*.json'))+list((images/'models').glob('k*/*.json')):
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
    for table in sorted(historical):
        clauses.cl(*(-clauses.T[q][x][j] for q,row in enumerate(table) for x,j in enumerate(row)))
    (out/'inherited.log').write_text(''.join(f'{t} {d} {w}\n' for t,d,w in evidence.values()))
    print('states',k,'positives',args.positives,'direct inequalities',len(constraints),
          'inherited cuts',len(evidence),'old tables blocked',len(historical),flush=True)
    seen = set()
    for i in range(args.rounds):
        solved = clauses.solve(out,args.seconds,args.seed+i)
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
        diagnostic, *least = report.stdout.splitlines()
        t,d,*path = diagnostic.split()
        t,d=int(t),int(d)
        if t<0:
            (out/f'{i:03}.terminal').write_text(report.stdout)
            print('LEAST COMPLETION CANDIDATE' if t==-1 else 'TERMINAL PRODUCT LIMIT',flush=True)
            return
        used=set()
        flags=[]
        u=actual[t]
        for v in path:
            assert u[-1]==v[-1] and run(table,u[:-1])==run(table,v[:-1])
            p,q=u[:-1],v[:-1]
            while p and q and p[-1]==q[-1]:
                p,q=p[:-1],q[:-1]
            if p!=q:
                key=tuple(sorted((p,q)))
                assert key not in constraints
                if key not in used:
                    used.add(key)
                    bit,=clauses.vars(1)
                    for a,b in zip(clauses.at(p),clauses.at(q)):
                        clauses.cl(-bit,-a,-b)
                    flags.append(bit)
            u=fold(value(v))
        assert path and flags and distance(path[-1],d)==d
        clauses.cl(*flags)
        for a,b in bad:
            assert fold(value(a))==b
            clauses.cl(-clauses.accepts(a),clauses.accepts(b))
        (out/f'{i:03}.terminal').write_text(report.stdout)
        print('terminal proof',t,'steps',len(path),'disjuncts',len(flags),'forbidden_offset',d,flush=True)
    print('ROUND_LIMIT',flush=True)

if __name__=='__main__':
    parser = argparse.ArgumentParser()
    for key in ('package','previous','prior','images','native','output'):
        parser.add_argument(key)
    for key in ('states','rounds','seconds','seed','batch','positives','terminal_seeds','isolate_seed','load_joint'):
        parser.add_argument(key,type=int)
    search(parser.parse_args())
