"""Check archived letter-uniform covers, exact CNFs, and LRAT refutations."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import shutil
import subprocess
from types import SimpleNamespace

import letter_cover


def audit(args):
    root=Path(args.archive).resolve()
    work=Path(args.work).resolve()
    for trial in json.loads((root/'letter-trials.json').read_text()):
        name=trial['name']
        config=SimpleNamespace(library=args.library,parity=args.parity,fibers=args.fibers,
            parent=str(Path(args.history[0])/(trial['parent']+'.json')),mode=trial['mode'],
            history=args.history+([str(root/'models')] if trial['current_history'] else []))
        cover,actual,known,canonical,rows,arithmetic=letter_cover.setup(config)
        seen,hits=0,0
        models=root/'models'/name
        log=(root/'models'/(name+'.log')).read_text().splitlines()
        hashes={int(f[1]):(f[7],f[8]) for line in log if line.startswith('round ') if (f:=line.split())}
        for i,(digest,status) in sorted(hashes.items()):
            cnf=cover.dimacs()
            assert hashlib.sha256(cnf).hexdigest()==digest,(name,i)
            if status!='MODEL':
                assert i==max(hashes)
                assert status==trial['stop']
                if status=='UNSAT':
                    formula=work/(name+'.cnf')
                    formula.write_bytes(cnf)
                    proof=work/(name+'.lrat')
                    with lzma.open(root/'proofs'/(name+'.lrat.xz'),'rb') as src,proof.open('wb') as dst:
                        shutil.copyfileobj(src,dst)
                    expected=trial['proof_sha256']
                    with proof.open('rb') as stream:
                        proof_hash=hashlib.file_digest(stream,'sha256').hexdigest()
                    assert proof_hash==expected
                    print(name,'checking exact UNSAT proof',flush=True)
                    subprocess.run([args.python,str(Path(args.parity)/'check_rup.py'),
                                    str(formula),str(proof)],check=True)
                    if args.lean:
                        program=work/'VerifyLRAT.lean'
                        shutil.copyfile(Path(args.parity)/'VerifyLRAT.lean.in',program)
                        subprocess.run([args.lean,'--run',str(program),str(formula),str(proof)],check=True)
                continue
            f=models/f'{i:03}.json'
            skip=f.with_suffix('.skip')
            record=json.loads((skip if skip.is_file() else f).read_text())
            choices=record['choice']
            assert len(choices)==19 and all(type(x) is int and 0<=x<len(cover.maps) for x in choices)
            table=cover.lift(choices,canonical)
            cover.exclude_assignment(choices)
            if skip.is_file():
                assert table in known and not f.is_file()
                continue
            assert table not in known and table==tuple(map(tuple,record['transition']))
            known.add(table)
            report=f.with_suffix('.quotient').read_text()
            if args.native:
                assert report==letter_cover.check_native(args.native,table)
            head,*paths=report.splitlines()
            assert head.endswith('complete 1') and paths
            for t,path in rows(report):
                letter_cover.verify_path(table,actual,t,path,arithmetic)
                cover.exclude_path(t,path,actual)
            seen+=1
            hits+=len(paths)
        assert seen==trial['models']==len(list(models.glob('*.json')))
        print(name,seen,'new models;',hits,'arithmetic paths;',trial['stop'],flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    for key in ('library','parity','fibers','archive','work','python'):
        p.add_argument(key)
    p.add_argument('history',nargs='+')
    p.add_argument('--native')
    p.add_argument('--lean')
    audit(p.parse_args())
