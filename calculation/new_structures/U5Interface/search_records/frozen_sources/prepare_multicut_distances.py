#!/usr/bin/env python3
"""Compute only missing five-cut distances using the existing window graph tool."""
import hashlib
import json
from pathlib import Path
import subprocess
import numpy as np

HERE=Path(__file__).resolve().parent
U5=HERE.parent/'u5_candidate'


def main():
    index=json.loads((HERE/'u5_multicut_window_index.json').read_text())
    projections={}
    for row in index['rows']:
        for cut,key in enumerate(row['targets_by_cut']):
            projections.setdefault((row['word'],key),[]).append([cut,row['phase']])
    missing={}
    for word,key in sorted(projections):
        if not (U5/f'distance_{word}_{key}.bin').exists() and not (HERE/f'distance_{word}_{key}.bin').exists():
            missing.setdefault(word,[]).append(key)
    fresh=[]
    for word,keys in missing.items():
        forward=U5/f'window_{word}.bin'
        if not forward.exists():
            phase=['1000','0001','0010','0100'].index(word)
            forward=HERE/f'window4_{phase}.bin'
        targets=HERE/f'multicut_missing_targets_{word}.txt'
        targets.write_text('\n'.join(map(str,keys))+'\n')
        result=subprocess.run([str(U5/'target_windows'),word,str(forward),str(targets),str(HERE)],
                              capture_output=True,text=True,check=True)
        records=[json.loads(line) for line in result.stdout.splitlines()]
        assert len(records)==len(keys)
        fresh.extend(records)
        print(json.dumps(dict(event='new_distances',word=word,count=len(records))),flush=True)
    records=[]
    for (word,key),uses in sorted(projections.items()):
        old=U5/f'distance_{word}_{key}.bin'
        path=old if old.exists() else HERE/f'distance_{word}_{key}.bin'
        distances=np.fromfile(path,dtype='<u2')
        bits=2*len(word)+4*word.count('1')
        assert len(distances)==1<<bits and distances[key]==0
        assert np.count_nonzero(distances==0)==1
        finite=distances[distances<65535]
        records.append(dict(word=word,target=key,uses=uses,
            path=str(path),source='reused' if path==old else 'new',
            coreachable=len(finite),max_distance=int(finite.max()),
            sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
    output=dict(window=index['window'],records=records,new_tables=len(fresh),
                reused_tables=sum(row['source']=='reused' for row in records),
                scope='Necessary projected distance filters only; no rooted orbit or exclusion asserted.')
    (HERE/'u5_multicut_distances.json').write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps(dict(event='complete',total=len(records),new=len(fresh),reused=output['reused_tables'])),flush=True)


if __name__=='__main__':main()
