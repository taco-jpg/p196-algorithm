"""Audit archive covers, exact arithmetic refutations and the exhausted CNF."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys

import lift


def reconstruct(cover, voltage):
    width = 1 << cover.bits
    assert len(voltage) == 19*len(cover.table)
    assert all(type(tag) is int and 0 <= tag < width for tag in voltage)
    table = [[width*r + (tag ^ voltage[19*q+x]) for x,r in enumerate(row)]
             for q,row in enumerate(cover.table) for tag in range(width)]
    return lift.canonical(table)[0]


def dimacs(cover):
    body = ''.join(' '.join(map(str,c))+' 0\n' for c in cover.cnf)
    return ('p cnf %d %d\n' % (cover.count,len(cover.cnf)) + body).encode()


def check_archive(args):
    root = Path(__file__).resolve().parent
    manifest = json.loads((root/'trials.json').read_text())
    history = [Path(p) for p in args.history]
    parents = sorted({f for p in history for f in p.glob('*/*.json')})
    originals = {}
    for f in parents:
        row = json.loads(f.read_text())
        if 'transition' in row:
            originals[f] = lift.canonical(row['transition'])[0]
    observed = set()
    repeated = 0
    totals = Counter()
    actual = lift.orbit()
    for trial in manifest:
        parent = Path(args.prior)/(trial['parent']+'.json')
        cover = lift.CoverSearch(originals[parent],trial['bits'])
        for f in sorted(originals):
            report = f.with_suffix('.quotient')
            if report.exists():
                for t,path in lift.rows(report.read_text()):
                    cover.path(t,path,actual)

        name=trial['name']
        directory=root/'covers'/name
        logged=(root/'covers'/f'{name}.log').read_text().splitlines()
        hashes={int(tokens[1]):tokens[7] for row in logged if row.startswith('round ')
                if (tokens:=row.split())}
        for f in sorted(directory.glob('*.json')):
            model=json.loads(f.read_text())
            voltage=model['voltage']
            table=reconstruct(cover,voltage)
            assert table==tuple(map(tuple,model['transition']))
            assert table not in originals.values()
            if table in observed:
                repeated+=1
            observed.add(table)
            digest=hashlib.sha256(dimacs(cover)).hexdigest()
            assert digest==hashes[int(f.stem)],f
            cover.cnf.append(tuple(
                -cover.edge(q,x,j) if voltage[19*q+x] & (1<<j) else cover.edge(q,x,j)
                for q in range(len(cover.table)) for x in range(19) for j in range(cover.bits)
            ))
            report=f.with_suffix('.quotient').read_text()
            head,*_=report.splitlines()
            assert head.endswith('complete 1'),f
            if args.native:
                native = str(Path(args.native).resolve())
                payload=[str(len(table))]+['0 '+' '.join(map(str,row)) for row in table]
                job=subprocess.run([native,'1500000','125'],check=True,text=True,
                                   capture_output=True,input='\n'.join(payload)+'\n')
                assert job.stdout==report,f
            n=0
            for t,path in lift.rows(report):
                u=actual[t]
                for w in path:
                    assert lift.run(table,u)==lift.run(table,w),f
                    u=lift.fold(lift.step(lift.ordinary(w)))
                final=str(lift.step(lift.ordinary(path[-1])))
                assert final==final[::-1],f
                cover.path(t,path,actual)
                n+=1
            assert n
            totals[name,'models']+=1
            totals[name,'paths']+=n
        if trial.get('exhausted'):
            final=dimacs(cover)
            assert (directory/'exhausted.cnf').read_bytes()==final
            assert hashlib.sha256(final).hexdigest()==hashes[max(hashes)]
    print('Trials:',sorted(totals.items()))
    print('PASS:',len(observed),'distinct covers;',repeated,'overlaps across trials.')


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('library')
    parser.add_argument('prior')
    parser.add_argument('history',nargs='+')
    parser.add_argument('--native')
    args=parser.parse_args()
    sys.path.insert(0,args.library)
    from audit_models import fold,ordinary,run,step
    lift.fold,lift.ordinary,lift.run,lift.step=fold,ordinary,run,step
    check_archive(args)
