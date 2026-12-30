"""Replay only the four formerly open matrices, preserving the archived SHA-256 checks."""
import ast
from array import array
from collections import deque
from itertools import permutations
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from strip import actual, padded, decode

root=Path(__file__).resolve().parent.parent/'folded-dfa-196-fusion'
prior=root/'compact-terminal-search'
def function(path,names):
    # Reuse just the archived pure functions, avoiding unrelated search imports.
    source=path.read_text()
    body=[f for f in ast.parse(source).body if isinstance(f,ast.FunctionDef) and f.name in names]
    assert [f.name for f in body]==names
    exec(compile(ast.Module(body=body,type_ignores=[]),str(path),'exec'),globals())

function(root/'euler-refinement'/'recency.py',['automaton'])
function(root/'precedence-refinement'/'search.py',['move_front'])
ORDERS=tuple(permutations((1,2,3)))
REGISTER=tuple(tuple(ORDERS.index(move_front(order,event)) for event in range(4)) for order in ORDERS)
function(prior/'search_resets.py',['register','emit_reset'])

def sha(path):
    with open(path,'rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def run(table,w):
    p,c=w
    trace=[0]
    for x in p: trace.append(table[19*trace[-1]+x])
    return trace,c

def main(filter6):
    assert sys.byteorder=='little' and array('I').itemsize==4
    assert sha(filter6)=='4d731ed518e02e5acb73c5c44784ea4722b25036d23d4f910d466c1039f7c708'
    data=prior/'results'
    rows=[json.loads(l) for l in (data/'reset.log').read_text().splitlines()]
    guards=set((data/'next-prefixes.txt').read_text().splitlines())
    for row in rows:
        guards.difference_update(row.get('pre_isolated',[]))
    orbit=list(actual(118))
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        a=SimpleNamespace(work=d,base=filter6.resolve().parent,emitter=str(d/'emit_reset'))
        subprocess.run(['g++','-std=c++20','-O2',str(prior/'emit_reset.cpp'),'-o',a.emitter],check=True)
        assert filter6.name=='filter6.dfa'
        matrix=d/'table.bin'
        for row in rows:
            assert len(guards)==row['prefixes']
            guards.update(row.get('pre_isolated',[]))
            j=row['round']
            if j<2: continue
            n=emit_reset(a,row['markers'],guards,matrix,register(row['length_cutoff'],row['mode']))
            assert n==row['states'] and sha(matrix)==row['sha256']
            table=array('I')
            with open(matrix,'rb') as f: table.fromfile(f,n*19)
            result=dict(round=j,states=n,sha256=row['sha256'],paths=[])
            for t,s in [(74,'fsnE'),(96,'fsnE'),(118 if j==3 else 109,'efoC')]:
                source=orbit[t]
                m=len(source[0])-4
                alias=padded(s,m)
                a1,c1=run(table,source)
                a2,c2=run(table,alias)
                assert c1==c2 and a1[-1]==a2[-1]
                assert a2[-4]==a2[-5]
                assert len(source[0])==len(alias[0])
                x=decode(alias)
                values=[x]
                for _ in range(11 if s=='fsnE' else 10):
                    x+=int(str(x)[::-1])
                    values.append(x)
                assert str(x)==str(x)[::-1]
                result['paths'].append(dict(t=t,pattern=s,zeros=m,center=c1,source=a1,alias=a2,values=values))
            print(json.dumps(result,separators=(',',':')),flush=True)
            del table
if __name__=='__main__':
    main(Path(sys.argv[1]))
