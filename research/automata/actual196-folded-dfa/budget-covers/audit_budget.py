"""Replay bounded fiber searches, their arithmetic paths and exact SAT proofs."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import shutil
import subprocess
import sys
from types import SimpleNamespace

import budget_cover


def verify_proof(root,work,name,cnf,digest,args):
    formula=work/(name+'.cnf')
    formula.write_bytes(cnf)
    proof=work/(name+'.lrat')
    with lzma.open(root/'proofs'/(name+'.lrat.xz'),'rb') as src,proof.open('wb') as dst:
        shutil.copyfileobj(src,dst)
    with proof.open('rb') as file:
        assert hashlib.file_digest(file,'sha256').hexdigest()==digest
    subprocess.run([sys.executable,str(Path(args.parity)/'check_rup.py'),
                    str(formula),str(proof)],check=True)
    if args.lean:
        program=work/'VerifyLRAT.lean'
        shutil.copyfile(Path(args.parity)/'VerifyLRAT.lean.in',program)
        subprocess.run([args.lean,'--run',str(program),str(formula),str(proof)],check=True)


def audit(args, prepare=None):
    for p in (args.colors,args.letters):
        sys.path.insert(0,p)
    import color_cover,letter_cover
    root=Path(args.archive).resolve()
    work=Path(args.work).resolve()
    distinct=set()
    total_paths=0
    cases=json.loads((root/'trials.json').read_text())
    for trial in cases:
        name=trial['name']
        earlier=work/('history-'+name)
        earlier.mkdir(exist_ok=True)
        for old in trial['current_history']:
            (earlier/old).symlink_to(root/'models'/old,target_is_directory=True)
        config=SimpleNamespace(library=args.library,parity=args.parity,fibers=args.fibers,letters=args.letters,
            parent=str(Path(args.history[0])/(trial['base']+'.json')),base_key=trial['base'],cliques=args.cliques,
            extra=trial.get('extra'),tags=3,mode='function',allow_uniform=True,
            history=args.history+([str(earlier)] if trial['current_history'] else []))
        setup=color_cover.setup if trial['engine']=='color' else budget_cover.setup
        cover,actual,known,canonical,rows,arithmetic=setup(config)
        if prepare is not None:
            prepare(cover,args.cliques,trial['base'])
        models=root/'models'/name
        log=(root/'models'/(name+'.log')).read_text().splitlines()
        checks={int(f[1]):(f[7],f[8]) for line in log if line.startswith('round ') if (f:=line.split())}
        assert checks
        seen,hits=0,0
        for i,(digest,status) in sorted(checks.items()):
            cnf=cover.dimacs()
            assert hashlib.sha256(cnf).hexdigest()==digest,(name,i)
            if status!='MODEL':
                assert i==max(checks) and status==trial['stop']
                if status=='UNSAT':
                    print(name,'checking exact UNSAT proof',flush=True)
                    verify_proof(root,work,name,cnf,trial['proof_sha256'],args)
                continue
            file=models/f'{i:03}.json'
            skip=file.with_suffix('.skip')
            data=json.loads((skip if skip.is_file() else file).read_text())
            choices=data['choice']
            if trial['engine']=='color':
                colors=data['color']
                assert len(colors)==len(cover.base) and colors[0]==0 and set(colors)<={0,1}
                assert len(choices)==38 and all(type(k) is int and 0<=k<len(cover.maps) for k in choices)
                table=cover.lift(colors,choices,canonical)
                cover.exclude_assignment(colors,choices)
            else:
                assert len(choices)==len(cover.rows)
                assert all(type(k) is int and 0<=k<len(row) for k,row in zip(choices,cover.rows.values(),strict=True))
                table=cover.assign(choices,canonical)
                assert len(table)<=sum(cover.minima)+config.extra
                cover.exclude_assignment(choices)
            if skip.is_file():
                assert table in known and not file.is_file()
                continue
            assert table not in known and table not in distinct
            assert table==tuple(map(tuple,data['transition']))
            known.add(table)
            distinct.add(table)
            report=file.with_suffix('.quotient').read_text()
            if args.native:
                assert report==letter_cover.check_native(args.native,table)
            head,*paths=report.splitlines()
            assert head.endswith('complete 1') and paths
            for t,path in rows(report):
                letter_cover.verify_path(table,actual,t,path,arithmetic)
                cover.exclude_path(t,path,actual)
            seen+=1
            hits+=len(paths)
        if all(status=='MODEL' for _,status in checks.values()):
            assert log[-1]==trial['stop']=='ROUND_LIMIT'
        assert seen==trial['models']==len(list(models.glob('*.json')))
        print(name,seen,'new models;',hits,'arithmetic paths;',trial['stop'],flush=True)
        total_paths+=hits
    print('PASS:',len(distinct),'new distinct tables;',total_paths,'arithmetic paths.',flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    for key in ('library','parity','fibers','letters','colors','cliques','archive','work'):
        p.add_argument(key)
    p.add_argument('history',nargs='+')
    p.add_argument('--native')
    p.add_argument('--lean')
    audit(p.parse_args())
