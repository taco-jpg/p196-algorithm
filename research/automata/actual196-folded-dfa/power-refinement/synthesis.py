"""Fixed-size synthesis with exact run inequalities and arbitrary-length CEGIS."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import sys

def trace_constraints(directory, orbit, value, fold):
    pairs = set()
    def expect(t, q, d, u, v):
        assert u == orbit[t]
        n = value(v)
        for i in range(d+1):
            s = str(n)
            assert (s == s[::-1]) == (i == d)
            n += int(s[::-1])
        assert u[-1] == v[-1]
        gu,gv = u[:-1],v[:-1]
        tail = 0
        while tail < min(len(gu),len(gv)) and gu[-tail-1] == gv[-tail-1]:
            tail += 1
        if tail:
            gu,gv = gu[:-tail],gv[:-tail]
        assert gu != gv
        pairs.add(tuple(sorted((gu,gv))))
    for line in (directory.parent/'actions'/'identities.log').read_text().splitlines()[1:]:
        _,_,_,t,q,d,u,v = line.split()
        expect(int(t),int(q),int(d),u,v)
    for line in (directory.parent/'ordered'/'swaps.log').read_text().splitlines()[1:]:
        _,t,q,d,u,v = line.split()
        expect(int(t),int(q),int(d),u,v)
    for line in (directory/'powers.log').read_text().splitlines():
        if line.startswith('TRIALS '):
            continue
        _,_,_,t,q,d,_,u,v = line.split()
        expect(int(t),int(q),int(d),u,v)
    return sorted(pairs)

def main(parameters):
    path = Path(__file__).resolve().parent
    if not (path.parent/'actions').exists():
        path = Path(parameters.data).resolve()
    package = Path(parameters.package).resolve()
    dest = Path(parameters.output).resolve()
    sys.path.insert(0,str(package))
    os.chdir(package)
    from refine import DeepSAT, blockcheck, an, closure, fold, orbit, run, safety, value
    k = parameters.states
    dest.mkdir(parents=True,exist_ok=True)
    actual = orbit(max(95,parameters.samples))
    clauses = DeepSAT(k)
    block = blockcheck('blocks.txt') | blockcheck('deepblocks.txt')
    clauses.setup(an,sorted(block),[])
    for w in actual[:parameters.samples+1]:
        clauses.cl(clauses.accepts(w))
    constraints = trace_constraints(path, actual, value, fold)
    for p,q in constraints:
        for a,b in zip(clauses.at(p),clauses.at(q)):
            clauses.cl(-a,-b)
    # For letters 0 through 17, choose two distinct sources with one common target.
    for x in range(18):
        src1,src2,dst = (clauses.one(k) for _ in range(3))
        for i in range(k):
            clauses.cl(-src1[i],-src2[i])
            for j in range(k):
                clauses.cl(-src1[i],-dst[j],clauses.T[i][x][j])
                clauses.cl(-src2[i],-dst[j],clauses.T[i][x][j])
    historical = set()
    for f in sorted(Path('.').glob('*-*/*.json')):
        item = json.loads(f.read_text())
        table = item.get('transition')
        if table is not None and len(table) == k:
            historical.add(tuple(tuple(row) for row in table))
    def block_table(table):
        clauses.cl(*(-clauses.T[i][x][j] for i,row in enumerate(table) for x,j in enumerate(row)))
    for table in sorted(historical):
        block_table(table)
    print('states',k,'positives',parameters.samples+1,'direct inequalities',len(constraints),
          'anchored conflicts',len(block),'old tables blocked',len(historical),flush=True)
    newly_tested = set()
    for i in range(parameters.rounds):
        result = clauses.solve(dest,parameters.seconds,parameters.seed+i)
        digest = hashlib.sha256((dest/'next.cnf').read_bytes()).hexdigest()
        print('round',i,'variables',clauses.n,'clauses',clauses.count,'cnf',digest,
              result if isinstance(result,str) else 'MODEL',flush=True)
        if isinstance(result,str):
            return
        table, terminal = result
        key = tuple(map(tuple,table))
        assert key not in historical and key not in newly_tested
        assert all(run(table,p) != run(table,q) for p,q in constraints)
        assert all(len({r[x] for r in table}) < k for x in range(18))
        assert all(run(table,p) == j for j,p in enumerate(an))
        assert all(terminal[run(table,w[:-1])][ord(w[-1])-65] for w in actual[:parameters.samples+1])
        assert safety(table,terminal) is None
        bad, reached = closure(table,terminal,parameters.batch)
        print('closure states visited',reached,'failed implications',len(bad),flush=True)
        payload = dict(transition=table,terminal=terminal,counterexamples=bad)
        (dest/f'{i:03}.json').write_text(json.dumps(payload,separators=(',',':'))+'\n')
        if not bad:
            print('ARITHMETIC CANDIDATE: must synthesize and check Lean rows',flush=True)
            return
        newly_tested.add(key)
        for u,v in bad:
            assert fold(value(u)) == v
            clauses.cl(-clauses.accepts(u),clauses.accepts(v))
        # Avoid revisiting the table only when a terminating word shares the
        # terminal state and center of a literal forced positive.
        cells = {(run(table,u[:-1]),u[-1]): t for t,u in enumerate(actual)}
        witnessed = False
        for u,_ in bad:
            cell = run(table,u[:-1]),u[-1]
            if cell not in cells:
                continue
            n = value(u)
            for d in range(97):
                s = str(n)
                if s == s[::-1]:
                    witnessed = True
                    (dest/f'{i:03}.refutation').write_text(f'{cells[cell]} {d} {u}\n')
                    break
                n += int(s[::-1])
            if witnessed:
                break
        if witnessed:
            block_table(table)
        else:
            # A closure violation of one assignment does not reject all final bits.
            # Halt rather than mistaking an exact-table block for a sound cut.
            print('CLOSURE WITNESS ONLY',flush=True)
            return
    print('ROUND_LIMIT',flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    for key in ('package','data','output'):
        parser.add_argument(key)
    for key in ('states','samples','rounds','seconds','seed','batch'):
        parser.add_argument(key,type=int)
    main(parser.parse_args())
