#!/usr/bin/env python3
"""Exact replay of the established SevenColumn.prefixPredecessors equations.

No decimal orbit search or new inverse semantics is used. The finite
layers are candidate certificates; their Lean by-decide proofs and actual
completeness adapter remain the mathematical verification.
"""
from functools import lru_cache
from pathlib import Path
import hashlib
import json

HERE=Path(__file__).resolve().parent

def prefix_predecessors(word):
    word=tuple(word)
    def carry(a,c): return (a+c)//10
    def digit(a,c): return (a+c)%10
    @lru_cache(None)
    def no_overflow(i,x,y):
        if i==len(word): return ((),)
        out=[]
        for a in range(19):
            for z in range(2):
                if carry(a,z)==y and word[i]==digit(a,x)+digit(a,z):
                    out.extend((a,)+tail for tail in no_overflow(i+1,carry(a,x),z))
        return tuple(out)
    @lru_cache(None)
    def overflow_tail(i,previous,x,y):
        if i==len(word):
            return ((),) if any(carry(previous,z)==y for z in range(2)) else ()
        out=[]
        for a in range(19):
            for z in range(2):
                if carry(previous,z)==y and word[i]==digit(a,x)+digit(previous,z):
                    out.extend((a,)+tail for tail in overflow_tail(i+1,a,carry(a,x),z))
        return tuple(out)
    out=[p for p in no_overflow(0,0,0) if p and p[0]>0]
    if word and 0<word[0]<=10:
        first=word[0]+9 if word[0]<=9 else 9
        out.extend((first,)+p for p in overflow_tail(1,first,carry(first,0),1))
    return out

def main():
    saved=json.loads((HERE/'third_predecessor_image_depth.json').read_text())
    current=[p for p in prefix_predecessors((9,)*5) if p[0]==18]
    levels=[current]
    for _ in range(5):
        # Exactly the saved deduplication order; multiplicities play no role.
        current=list(dict.fromkeys(q for p in current for q in prefix_predecessors(p)))
        levels.append(current)
    expected=saved['prefix']['levels']
    assert [list(map(list,l)) for l in levels]==expected
    assert list(map(len,levels))==[8,5,6,5,2,0]
    assert levels[-2]==[(1,2,10,8,5),(1,2,10,8,7)]
    for p in levels[-2]:
        assert prefix_predecessors(p)==[]
    roots=[HERE/'lean',HERE.parent/'lean',HERE.parents[1]/'lean']
    lean=next(p for p in roots if (p/'P196').is_dir())
    sources={}
    for name in ['ThirdPredecessorImageDepthFinite','ThirdPredecessorImageDepth']:
        p=lean/'P196'/'X07AdaptiveZeros'/(name+'.lean')
        sources[name]=hashlib.sha256(p.read_bytes()).hexdigest()
    print(json.dumps(dict(status='exact_existing_inverse_reproduction_pass',
        prefix_length=5,layer_sizes=list(map(len,levels)),
        source_sha256=sources),indent=2))

if __name__=='__main__': main()

