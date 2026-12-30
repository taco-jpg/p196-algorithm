#!/usr/bin/env python3
"""Condition exact short suffix supports on the one global U5 cut selector."""
import functools
import gc
import hashlib
from pathlib import Path
import multicut_window_filters as windows


@functools.lru_cache(None)
def distance(word,key):
    data=windows.individual_distance(word,key)
    return data,int(data[data<65535].max())


class RootCapture:
    """Reuse the existing mux clauses while capturing its final unit root.

    The audited encoder emits four length-three clauses for every mux and
    exactly one final length-one root clause. Capture only that last unit;
    the caller installs a selector implication instead.
    """
    def __init__(self,E):self.encoder=E;self.root=None
    def new(self,*args,**kwargs):return self.encoder.new(*args,**kwargs)
    def add(self,clause):
        if len(clause)==1:
            assert self.root is None,'Unexpected additional unit in generic BDD encoder.'
            self.root=clause[0]
        else:self.encoder.add(clause)


def add_filters(E,X,L,H,target,interfaces,selectors,remaining):
    T=target['period'];K=len(X[0]);w=4
    assert len(selectors)==len(interfaces)==5 and len(E.digits)==2*T*K
    requested=sorted(set(map(int,remaining)))
    assert all(1<=r<K for r in requested)
    if not hasattr(E,'_suffix_installed'):E._suffix_installed=set()
    fresh=[r for r in requested if r not in E._suffix_installed]
    phase_targets=windows.window_targets(target,interfaces,w,deduplicate=False)
    existing=windows.existing;existing.distance=distance;existing.diagram.cache_clear()
    before_vars,before_clauses=E.nv,E.nc;nodes_by_remaining={};shared_roots=0
    for r in fresh:
        cut=K-r;node_count=0
        for phase,(word,keys) in enumerate(phase_targets):
            ts=[(phase+j)%T for j in range(w)]
            inputs=[L[t][cut] for t in ts]+[H[t][cut] for t in ts]
            for t in ts:
                if target['clock'][t]=='1':inputs.extend(windows.digit_bits(E,t,cut-1,K))
            roots={}
            for j,key in enumerate(keys):
                if key not in roots:
                    _,maxd=distance(word,key)
                    bdd=existing.diagram(word,key,min(r,maxd))
                    capture=RootCapture(E);existing.add_diagram(capture,bdd,inputs)
                    assert capture.root is not None
                    roots[key]=capture.root;node_count+=len(bdd[1]);shared_roots+=1
                E.add([-selectors[j],roots[key]])
        E._suffix_installed.add(r);nodes_by_remaining[str(r)]=node_count
    result=dict(kind='selector-conditioned exact target distance <= remaining columns',window=w,
                installed_remaining=sorted(E._suffix_installed),new_remaining=fresh,
                nodes_by_remaining=nodes_by_remaining,distinct_roots=shared_roots,
                added_variables=E.nv-before_vars,added_clauses=E.nc-before_clauses,
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    # The solver already owns its clauses; release table and construction caches.
    existing.diagram.cache_clear();distance.cache_clear()
    windows.individual_distance.cache_clear();windows.union_distance.cache_clear();gc.collect()
    return result
