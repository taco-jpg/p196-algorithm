#!/usr/bin/env python3
"""Existing temporal-window relaxation, with distance to any of five U5 cuts."""
import functools
import hashlib
import json
import os
from pathlib import Path
import sys
import numpy as np

HERE=Path(__file__).resolve().parent
U5=HERE if (HERE/'target_filtered_sat.py').exists() else HERE.parent/'u5_candidate'
DATA=Path(os.environ.get('P196_U5_DATA',str(HERE)))
sys.path.insert(0,str(U5))
import target_filtered_sat as existing

TrackEnc=existing.TrackEnc


@functools.lru_cache(None)
def individual_distance(word,key):
    path=DATA/f'distance_{word}_{key}.bin'
    if not path.exists():path=U5/path.name
    data=np.fromfile(path,dtype='<u2')
    bits=2*len(word)+4*word.count('1')
    assert len(data)==1<<bits and data[key]==0
    return data


@functools.lru_cache(None)
def union_distance(word,keys):
    arrays=[individual_distance(word,key) for key in keys]
    finite=arrays[0]<65535
    # The five targets are joined by one concrete five-column cycle.
    # Their unrestricted co-reachability sets must therefore be identical.
    assert all(np.array_equal(finite,array<65535) for array in arrays[1:])
    out=np.minimum.reduce(arrays)
    return out,int(out[out<65535].max())


def window_targets(target,interfaces,w=4,deduplicate=True):
    T=target['period'];clock=target['clock'];out=[]
    for phase in range(T):
        ts=[(phase+j)%T for j in range(w)]
        word=''.join(clock[t] for t in ts);keys=[]
        for port in interfaces:
            key=sum(port['low'][t]<<j for j,t in enumerate(ts))
            key|=sum(port['high'][t]<<(w+j) for j,t in enumerate(ts))
            shift=2*w
            for t in ts:
                if clock[t]=='1':key|=port['lag'][t]<<shift;shift+=4
            keys.append(key)
        out.append((word,tuple(sorted(set(keys))) if deduplicate else tuple(keys)))
    return out


def digit_bits(E,t,i,K):
    if not hasattr(E,'_window_lag_bits'):E._window_lag_bits={}
    key=(t,i)
    if key not in E._window_lag_bits:
        E._window_lag_bits[key]=existing.digitbits(E,E.digits[2*(t*K+i)+1])
    return E._window_lag_bits[key]


def add_filters(E,X,L,H,target,interfaces):
    T=target['period'];K=len(X[0]);w=4
    assert len(E.digits)==2*T*K
    phase_targets=window_targets(target,interfaces,w)
    for word,keys in phase_targets:union_distance(word,keys)
    # Reuse the audited generic BDD construction and mux clauses unchanged.
    existing.distance=union_distance
    existing.diagram.cache_clear()
    original_vars,original_clauses=E.nv,E.nc
    bits=[[digit_bits(E,t,i,K) if target['clock'][t]=='1' else None
           for i in range(K)] for t in range(T)]
    for cut in range(1,K):
        for phase,(word,keys) in enumerate(phase_targets):
            _,maxd=union_distance(word,keys)
            bdd=existing.diagram(word,keys,min(K-cut,maxd))
            ts=[(phase+j)%T for j in range(w)]
            inputs=[L[t][cut] for t in ts]+[H[t][cut] for t in ts]
            for t in ts:
                if target['clock'][t]=='1':inputs.extend(bits[t][cut-1])
            existing.add_diagram(E,bdd,inputs)
    manifest=DATA/'u5_multicut_distances.json'
    return dict(window=w,kind='union of distances to all five cuts <= remaining exterior columns',
        shared_global_endpoint_selector=True,coreachable_masks_equal=True,
        unique_union_targets=len(set(phase_targets)),diagrams=existing.diagram.cache_info().currsize,
        added_variables=E.nv-original_vars,added_clauses=E.nc-original_clauses,
        distance_manifest_sha256=hashlib.sha256(manifest.read_bytes()).hexdigest(),
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=='__main__':
    from u5_cut_interfaces import derive
    target=json.loads((U5/'target.json').read_text());cuts=derive(target)
    pairs=window_targets(target,cuts['interfaces'])
    for word,keys in pairs:union_distance(word,keys)
    print(json.dumps(dict(phases=len(pairs),unique_union_targets=len(set(pairs)),
                         coreachable_masks_equal=True)))
