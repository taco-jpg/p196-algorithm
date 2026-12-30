"""Check exact SAT inputs and arithmetic refutations for learned state colors."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
from types import SimpleNamespace

import color_cover
import edge_obstruction


def check_proof(args,root,work,name,cnf,digest):
    formula=work/(name+'.cnf')
    formula.write_bytes(cnf)
    proof=root/'proofs'/(name+'.lrat')
    assert hashlib.sha256(proof.read_bytes()).hexdigest()==digest
    subprocess.run([sys.executable,str(Path(args.parity)/'check_rup.py'),
                    str(formula),str(proof)],check=True)
    if args.lean:
        program=work/'VerifyLRAT.lean'
        shutil.copyfile(Path(args.parity)/'VerifyLRAT.lean.in',program)
        subprocess.run([args.lean,'--run',str(program),str(formula),str(proof)],check=True)


def audit(args):
    sys.path.insert(0,args.letters)
    import letter_cover
    root=Path(args.archive).resolve()
    work=Path(args.work).resolve()
    configs={}
    total_models=0
    total_paths=0
    for trial in json.loads((root/'trials.json').read_text()):
        name=trial['name']
        seen=0
        hits=0
        prior=work/('history-'+name)
        prior.mkdir(exist_ok=True)
        for earlier in trial['current_history']:
            (prior/earlier).symlink_to(root/'models'/earlier,target_is_directory=True)
        config=SimpleNamespace(library=args.library,parity=args.parity,fibers=args.fibers,letters=args.letters,
            parent=str(Path(args.history[0])/(trial['parent']+'.json')),mode=trial['mode'],
            tags=trial['tags'],allow_uniform=trial['allow_uniform'],history=args.history+([str(prior)] if trial['current_history'] else []))
        configs[name]=config
        setup=letter_cover.setup if trial['engine']=='letter' else color_cover.setup
        cover,actual,known,canonical,rows,arithmetic=setup(config)
        models=root/'models'/name
        log=(root/'models'/(name+'.log')).read_text().splitlines()
        hashes={int(f[1]):(f[7],f[8]) for line in log if line.startswith('round ') if (f:=line.split())}
        assert hashes
        for i,(digest,status) in sorted(hashes.items()):
            cnf=cover.dimacs()
            assert hashlib.sha256(cnf).hexdigest()==digest,(name,i)
            if status!='MODEL':
                assert i==max(hashes) and status==trial['stop']
                if status=='UNSAT':
                    print(name,'checking exact UNSAT proof',flush=True)
                    check_proof(args,root,work,name,cnf,trial['proof_sha256'])
                continue
            f=models/f'{i:03}.json'
            skip=f.with_suffix('.skip')
            data=json.loads((skip if skip.is_file() else f).read_text())
            choices=data['choice']
            assert all(type(x) is int and 0<=x<len(cover.maps) for x in choices)
            if trial['engine']=='letter':
                assert len(choices)==19
                table=cover.lift(choices,canonical)
                cover.exclude_assignment(choices)
            else:
                colors=data['color']
                assert len(colors)==len(cover.base) and colors[0]==0 and set(colors)<={0,1}
                assert len(choices)==38
                if not trial['allow_uniform']:
                    assert set(colors)=={0,1} and choices[:19]!=choices[19:]
                table=cover.lift(colors,choices,canonical)
                cover.exclude_assignment(colors,choices)
            if skip.is_file():
                assert table in known and not f.is_file()
                continue
            assert table not in known and table==tuple(map(tuple,data['transition']))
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
        if all(status=='MODEL' for _,status in hashes.values()):
            assert log[-1]==trial['stop']=='ROUND_LIMIT'
        assert seen==trial['models']==len(list(models.glob('*.json')))
        total_models+=seen
        total_paths+=hits
        print(name,seen,'new models;',hits,'arithmetic paths;',trial['stop'],flush=True)
    for trial in json.loads((root/'edge-trials.json').read_text()):
        name=trial['name']
        config=configs[trial['source']]
        config.paths=str(root/'proofs'/(name+'-paths.json'))
        assert len(json.loads(Path(config.paths).read_text()))==trial['paths']
        data=edge_obstruction.formula(config)
        assert hashlib.sha256(data).hexdigest()==trial['cnf_sha256']
        print(name,'checking independent edge maps on',trial['paths'],'arithmetic paths',flush=True)
        check_proof(args,root,work,name,data,trial['proof_sha256'])
    print('PASS:',total_models,'new distinct tables;',total_paths,'arithmetic paths.',flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    for key in ('library','parity','fibers','letters','archive','work'):
        p.add_argument(key)
    p.add_argument('history',nargs='+')
    p.add_argument('--native')
    p.add_argument('--lean')
    audit(p.parse_args())
