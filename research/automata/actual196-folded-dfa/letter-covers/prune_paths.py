"""Shrink an UNSAT list of arithmetic paths within a fixed solver budget."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import letter_cover


def main(args):
    full,actual,_,canonical,_,arithmetic=letter_cover.setup(args)
    fold,ordinary,_,step=arithmetic
    paths=json.loads(Path(args.paths).read_text())
    out=Path(args.output)
    out.mkdir(exist_ok=True,parents=True)
    scratch=out/'trial.cnf'

    def encode(samples):
        cover=type(full)(full.base,args.mode,canonical,fold,ordinary,step)
        for t,words in samples:
            cover.exclude_path(t,words,actual)
        return cover.dimacs()

    def try_paths(samples):
        scratch.write_bytes(encode(samples))
        proc=subprocess.run([args.cadical,'-q','-t','3','--seed=15401',str(scratch)],
                            capture_output=True,text=True)
        status={20:'UNSAT',10:'SAT',0:'TIMEOUT'}.get(proc.returncode,'PROCESS_FAILURE')
        print('tested',len(samples),status,flush=True)
        assert status!='PROCESS_FAILURE'
        return status=='UNSAT'

    assert try_paths(paths)
    attempts=1
    partitions=2
    while attempts<args.budget and partitions<=len(paths):
        width=(len(paths)+partitions-1)//partitions
        removed=False
        for start in range(0,len(paths),width):
            if attempts>=args.budget:
                break
            target=paths[:start]+paths[start+width:]
            attempts+=1
            if try_paths(target):
                paths=target
                removed=True
                break
        partitions=max(2,partitions//2) if removed else partitions*2
    data=encode(paths)
    (out/'exhausted.cnf').write_bytes(data)
    (out/'paths.json').write_text(json.dumps(paths,indent=2)+'\n')
    print('retained',len(paths),'paths across',attempts,'tests;',
          hashlib.sha256(data).hexdigest(),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    letter_cover.common(parser)
    for key in ('paths','output','cadical'):
        parser.add_argument(key)
    parser.add_argument('budget',type=int)
    parser.add_argument('history',nargs='+')
    main(parser.parse_args())
