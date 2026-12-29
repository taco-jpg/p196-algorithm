"""Rerun the exact terminal solver on every preserved transition table."""
from pathlib import Path
import json
import subprocess
import sys

def replay(program,models):
    count=0
    for f in sorted(Path(models).glob('k*/*.json')):
        data=json.loads(f.read_text())
        table=data['transition']
        k=len(table)
        n_seeds=126 if k in {45,51,58} else 1
        payload=[str(k)]+['0 '+' '.join(map(str,row)) for row in table]
        outcome=subprocess.run([program,'1000000',str(n_seeds)],input='\n'.join(payload)+'\n',
                               check=True,text=True,capture_output=True)
        assert outcome.stdout==f.with_suffix('.terminal').read_text(),str(f)
        count+=1
    assert count==48
    print(f'PASS: exact native replay of all {count} mask-independent refutations.')

if __name__=='__main__':
    replay(*sys.argv[1:])
