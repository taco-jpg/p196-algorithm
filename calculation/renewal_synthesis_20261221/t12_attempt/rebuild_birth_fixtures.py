#!/usr/bin/env python3
"""Rebuild the exact rooted prefix fixtures from pinned repository data.

Usage: python3 rebuild_birth_fixtures.py --repo ../p196-algorithm --check
The C++ reconstruction is adapted from the pinned khr.cpp interface BFS.
The non-12-periodic columns are read literally from its published N48 logs.
"""
import argparse
import json
import subprocess
import tempfile
from pathlib import Path

COMMIT='9959500fc224934d808725feff52f5175b6bdf1d'
SOURCE='calculation/decimal_frontier/round13/births_filter'
IDS=(69,1961,3824,9669,12874,14772)

def git_text(repo,path):
    return subprocess.check_output(['git','-C',str(repo),'show',f'{COMMIT}:{path}'],text=True)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--repo',type=Path,required=True)
    ap.add_argument('--check',action='store_true')
    ap.add_argument('--output-dir',type=Path,default=Path(__file__).resolve().parent)
    a=ap.parse_args()
    here=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix='p196_birth_heads_') as td:
        binary=Path(td)/'recover_birth_heads'
        subprocess.run(['g++','-std=c++17','-O3',str(here/'recover_birth_heads.cpp'),'-o',str(binary)],check=True)
        run=subprocess.run([str(binary)],capture_output=True,text=True,check=True)
        heads=json.loads(run.stdout)
        assert 'interfaces=22657 a0=70' in run.stderr
    records=[]
    for shard in range(4):
        path=f'{SOURCE}/out/N48/s{shard}.out'
        for lineno,line in enumerate(git_text(a.repo,path).splitlines(),1):
            if line.startswith('TSURV if='):
                ident=int(line.split('if=')[1].split()[0])
                if ident in IDS:records.append((ident,path,lineno,line))
    prefixes=[]
    provenance=[]
    for head in heads:
        ident=head['id']
        rec=[r for r in records if r[0]==ident]
        assert len(rec)==1,(ident,len(rec))
        _,path,line_no,line=rec[0]
        column=list(map(int,line.split(' col=')[1].strip(',').split(',')))
        assert len(column)==48
        columns=[c*4 for c in head['columns']]+[column]
        rows=[[c[(t+3)%48] for c in columns] for t in range(48)]
        prefixes.append({'id':ident,'width':len(columns),'rows':rows})
        provenance.append({'id':ident,'head_width':head['width'],'prefix_width':len(columns),
                           'birth_record_path':path,'birth_record_line':line_no,
                           'birth_record':line})
    assert tuple(h['id'] for h in heads)==IDS
    a.output_dir.mkdir(parents=True,exist_ok=True)
    for name,value in [('birth_heads.json',heads),('birth_prefixes.json',prefixes)]:
        path=a.output_dir/name
        if a.check:
            assert json.loads(path.read_text())==value,name
            print(f'PASS exact fixture reconstruction: {name}')
        else:
            path.write_text(json.dumps(value)+'\n')
    prov={'repository':'https://github.com/taco-jpg/p196-algorithm',
          'commit':COMMIT,'bfs_source':f'{SOURCE}/src/khr.cpp',
          'bfs_result':run.stderr.strip(),
          'derivation':'Repeat each recovered 12-phase head column four times, append the published 48-phase birth column, then rotate time by +3 to change clock 0001 into 1000.',
          'scope':'Concrete admissible finite root prefixes; no complete decimal orbit or certificate.',
          'cases':provenance}
    (a.output_dir/'birth_fixture_provenance.json').write_text(json.dumps(prov,indent=2)+'\n')

if __name__=='__main__':main()
