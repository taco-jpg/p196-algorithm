#!/usr/bin/env python3
"""Prepare missing U5 window tables, reusing every available exact cache file.

Run from the repository after applying this overlay. P196_REPO can select the
repository explicitly. The optional --reuse-only mode never invokes either
graph tool and is useful for checking an existing data collection.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import numpy as np
from u5_cut_interfaces import derive
import multicut_window_filters as windows

HERE=Path(__file__).resolve().parent
REPO=Path(os.environ.get('P196_REPO',str(next(p for p in Path(__file__).resolve().parents if (p / "AGENTS.md").is_file() and (p / "lean").is_dir()))))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def obtain(destination,candidates):
    if destination.exists():return 'cached'
    for source in candidates:
        if source.exists():
            try:os.link(source,destination)
            except OSError:shutil.copyfile(source,destination)
            return 'reused'
    return None


def tool(name,data_dir):
    source=HERE/(name+'.cpp');upstream=REPO/'calculation/bands/uniform-reachability/external-memory/bands/window.cpp'
    build=data_dir/'tools';build.mkdir(exist_ok=True)
    binary=build/name;stamp=build/(name+'.sha256')
    signature=hashlib.sha256(source.read_bytes()+upstream.read_bytes()).hexdigest()
    if not binary.exists() or not stamp.exists() or stamp.read_text().strip()!=signature:
        subprocess.run(['g++','-std=c++17','-O3','-I',str(REPO/'calculation/boundaries/reflected-five-interface'),
                        str(source),'-o',str(binary)],check=True)
        stamp.write_text(signature+'\n')
    return binary


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target',type=Path,default=HERE/'target.json')
    parser.add_argument('--data-dir',type=Path,default=HERE)
    parser.add_argument('--reuse-dir',type=Path,action='append',default=[])
    parser.add_argument('--reuse-only',action='store_true')
    args=parser.parse_args();assert sys.byteorder=='little','Current binary cache format requires a little-endian host.'
    data_dir=args.data_dir.resolve();data_dir.mkdir(parents=True,exist_ok=True)
    target=json.loads(args.target.read_text());cuts=derive(target)
    groups=windows.window_targets(target,cuts['interfaces']);needed={}
    uses={}
    for phase,(word,keys) in enumerate(groups):
        needed.setdefault(word,set()).update(keys)
        for key in keys:uses.setdefault((word,key),[]).append(phase)
    forward_records=[];new_distances=0;reused_distances=0;cached_distances=0
    for word,targets in sorted(needed.items()):
        forward=data_dir/f'window_{word}.bin'
        candidates=[folder/forward.name for folder in args.reuse_dir]
        if word in ('1000','0001','0010','0100'):
            phase=('1000','0001','0010','0100').index(word)
            candidates.extend(folder/f'window4_{phase}.bin' for folder in args.reuse_dir)
        origin=obtain(forward,candidates)
        if origin is None:
            if args.reuse_only:raise FileNotFoundError(forward)
            completed=subprocess.run([str(tool('window_scan',data_dir)),word,str(1<<24),str(forward)],
                                     text=True,capture_output=True,check=True)
            assert json.loads(completed.stdout)['status']=='complete'
            origin='generated'
        forward_records.append(dict(word=word,path=forward.name,origin=origin,sha256=digest(forward)))
        missing=[]
        for key in sorted(targets):
            destination=data_dir/f'distance_{word}_{key}.bin'
            source=obtain(destination,[folder/destination.name for folder in args.reuse_dir])
            if source=='cached':cached_distances+=1
            elif source=='reused':reused_distances+=1
            else:missing.append(key)
        if missing:
            if args.reuse_only:raise FileNotFoundError(f'{len(missing)} missing distances for {word}')
            query=data_dir/f'missing_targets_{word}.txt';query.write_text('\n'.join(map(str,missing))+'\n')
            completed=subprocess.run([str(tool('target_windows',data_dir)),word,str(forward),str(query),str(data_dir)],
                                     text=True,capture_output=True,check=True)
            rows=[json.loads(line) for line in completed.stdout.splitlines()]
            assert len(rows)==len(missing);new_distances+=len(rows)
        print(json.dumps(dict(word=word,forward=origin,new_targets=len(missing))),flush=True)
    records=[]
    for (word,key),phases in sorted(uses.items()):
        path=data_dir/f'distance_{word}_{key}.bin';dist=np.fromfile(path,dtype='<u2')
        assert len(dist)==1<<(2*len(word)+4*word.count('1'))
        assert dist[key]==0 and np.count_nonzero(dist==0)==1
        finite=dist[dist<65535]
        records.append(dict(word=word,target=key,path=path.name,phases=phases,
                            coreachable=len(finite),max_distance=int(finite.max()),sha256=digest(path)))
    windows.DATA=data_dir;windows.individual_distance.cache_clear();windows.union_distance.cache_clear()
    for word,keys in groups:windows.union_distance(word,keys)
    manifest=dict(window=4,period=target['period'],records=records,forward=forward_records,
        target_sha256=digest(args.target),new_tables=new_distances,reused_tables=reused_distances,
        cached_tables=cached_distances,coreachable_masks_equal=True,
        scope='Necessary projected filters; no rooted orbit or exclusion asserted.')
    (data_dir/'u5_multicut_distances.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps(dict(event='complete',tables=len(records),new=new_distances,
                         reused=reused_distances,cached=cached_distances,coreachable_masks_equal=True)),flush=True)


if __name__=='__main__':main()
