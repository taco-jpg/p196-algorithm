#!/usr/bin/env python3
"""Exact finite-state synthesis by necessary ICE constraints + full graph checks.

No width or period cutoff is used for a PASS or UNSAT statement. A wall-time
budget only produces UNDECIDED. Finite arithmetic chains are rejection proofs,
never evidence for nontermination.
"""
import argparse
import itertools
import json
import os
from pathlib import Path
import sys
import time

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,'/tmp/pro-r07-deps')
sys.path.insert(0,str(ROOT/'checker-work'))
from pysat.solvers import Solver
from pysat.formula import IDPool, CNF
from folded_dfa import (DFA, fold_integer, realize_fold, reverse_add,
    is_palindrome, successor_fold, safety_counterexample,
    closure_counterexample, nonempty_witness)


def canon(w):
    return tuple(w[0]),w[1]


def chain_to_pal(w,limit=100):
    n=realize_fold(w)
    chain=[n]
    for _ in range(limit):
        n=reverse_add(n)
        chain.append(n)
        if is_palindrome(n):
            return chain
    return None


class Learner:
    def __init__(self,k,seed,solver_name='cadical195'):
        self.k=k; self.seed=seed
        self.ids=IDPool()
        self.solver=Solver(name=solver_name)
        self.cnf=[]; self.prefixes=set(); self.words={}
        self.positive=set(); self.negative={}; self.implications=set()
        self.iterations=[]
        for q in range(k):
            for p in range(19):
                self.onehot([self.d(q,p,r) for r in range(k)])
        self.prefix(())
        self.clause([self.s((),0)])
        if seed is not None:
            self.add_positive(fold_integer(seed))
        else:
            self.add_nonempty()

    def v(self,*key): return self.ids.id(key)
    def d(self,q,p,r): return self.v('d',q,p,r)
    def s(self,w,q): return self.v('s',tuple(w),q)
    def e(self,q,c): return self.v('e',q,c)
    def clause(self,c): self.solver.add_clause(c); self.cnf.append(c)
    def onehot(self,vs):
        self.clause(vs)
        for a,b in itertools.combinations(vs,2):self.clause([-a,-b])

    def and_var(self,vs,key):
        v=self.v(*key)
        for a in vs:self.clause([-v,a])
        self.clause([v]+[-a for a in vs])
        return v

    def or_var(self,vs,key):
        v=self.v(*key)
        for a in vs:self.clause([v,-a])
        self.clause([-v]+vs)
        return v

    def add_nonempty(self):
        # Any nonempty canonical DFA language has a witness of <=k pairs:
        # first use p>0, then a shortest path between k internal states.
        reach=[self.or_var([self.d(0,p,q) for p in range(1,19)],('reach',1,q))
               for q in range(self.k)]
        for depth in range(2,self.k+1):
            prev=reach; reach=[]
            for q in range(self.k):
                terms=[prev[q]]
                for r in range(self.k):
                    for p in range(19):
                        terms.append(self.and_var([prev[r],self.d(r,p,q)],
                            ('reach_edge',depth,r,p,q)))
                reach.append(self.or_var(terms,('reach',depth,q)))
        # Every positive invariant orbit is unbounded, with digit length
        # increments in {0,1}; it therefore visits an even digit length.
        # A nonempty even-terminal language is a necessary invariant condition.
        terms=[]
        for q in range(self.k):
            for terminal in (0,):
                terms.append(self.and_var([reach[q],self.e(q,terminal)],
                    ('nonempty',q,terminal)))
        self.clause(terms)

    def prefix(self,w):
        w=tuple(w)
        if w in self.prefixes:return
        if w:self.prefix(w[:-1])
        self.prefixes.add(w)
        self.onehot([self.s(w,q) for q in range(self.k)])
        if w:
            for q in range(self.k):
                for r in range(self.k):
                    self.clause([-self.s(w[:-1],q),-self.d(q,w[-1],r),self.s(w,r)])

    def acceptance(self,w):
        w=canon(w)
        if w in self.words:return self.words[w]
        self.prefix(w[0]); a=self.v('accept',w); self.words[w]=a
        terminal=0 if w[1] is None else w[1]+1
        for q in range(self.k):
            self.clause([-self.s(w[0],q),-a,self.e(q,terminal)])
            self.clause([-self.s(w[0],q),a,-self.e(q,terminal)])
        return a

    def add_positive(self,w):
        w=canon(w)
        if w in self.positive:return False
        self.positive.add(w); self.clause([self.acceptance(w)]); return True

    def add_negative(self,w,chain=None):
        w=canon(w)
        if w in self.negative:return False
        if chain is None:chain=chain_to_pal(w,1)
        if chain is None or not is_palindrome(chain[-1]):raise ValueError('unproved negative')
        if fold_integer(chain[0])!=w:raise ValueError('negative realization mismatch')
        for u,v in zip(chain,chain[1:]):
            if reverse_add(u)!=v:raise ValueError('invalid negative arithmetic chain')
        self.negative[w]=chain; self.clause([-self.acceptance(w)]); return True

    def add_edge(self,u,v):
        u,v=canon(u),canon(v)
        if (u,v) in self.implications:return False
        if successor_fold(u)!=v:raise ValueError('false folded edge')
        self.implications.add((u,v)); self.clause([-self.acceptance(u),self.acceptance(v)]); return True

    def automaton(self,model):
        yes=set(x for x in model if x>0)
        trans=[[next(r for r in range(self.k) if self.d(q,p,r) in yes)
                for p in range(19)]for q in range(self.k)]
        ends=[[self.e(q,t) in yes for t in range(11)]for q in range(self.k)]
        return DFA(trans,ends)

    def dataset(self):
        return dict(states=self.k,base=10,seed=self.seed,
            positives=list(sorted(self.positive,key=repr)),
            negatives=list(sorted(self.negative,key=repr)),
            negative_chains=[dict(fold=w,integers=chain) for w,chain in sorted(self.negative.items(),key=lambda z:repr(z[0]))],
            implications=list(sorted(self.implications,key=repr)),
            nonempty=self.seed is None,requires_even_witness=self.seed is None,
            iterations=self.iterations,
            variables=self.ids.top,clauses=len(self.cnf))

    def save(self,path,status,**extra):
        data=self.dataset();data.update(status=status,**extra)
        Path(str(path)+'.json').write_text(json.dumps(data,indent=2)+'\n')
        if status=='UNSAT':
            f=CNF(from_clauses=self.cnf);f.to_file(str(path)+'.cnf')

    def warmup(self):
        for p in range(1,19):
            w=((p,),None); self.add_negative(w,chain_to_pal(w))
        for r in range(19):
            w=((1,r),None); self.add_negative(w,chain_to_pal(w))
        for c in range(1,10):
            w=((),c);self.add_negative(w,chain_to_pal(w))
        for p in range(1,19):
            for c in range(10):
                w=((p,),c); chain=chain_to_pal(w,20)
                if chain is not None:self.add_negative(w,chain)
                self.add_edge(w,successor_fold(w))

    def even_warmup(self):
        for p in range(1,19):
            for r in range(19):
                w=((p,r),None);chain=chain_to_pal(w,100)
                if chain is not None:self.add_negative(w,chain)
                self.add_edge(w,successor_fold(w))
        for r in range(19):
            for s in range(19):
                for a in (2,5):
                    w=((a,r,s),None);chain=chain_to_pal(w,100)
                    if chain is not None:
                        self.add_negative(w,chain);break

    def load_dataset(self,path):
        data=json.loads(Path(path).read_text())
        for w in data['positives']:self.add_positive(w)
        for item in data['negative_chains']:self.add_negative(item['fold'],item['integers'])
        for u,v in data['implications']:self.add_edge(u,v)

    def run(self,budget,path,warmup=True,accelerate=True):
        start=time.monotonic()
        if warmup:self.warmup()
        if self.seed is None:self.even_warmup()
        iteration=0
        while time.monotonic()-start<budget:
            iteration+=1;tic=time.monotonic()
            sat=self.solver.solve()
            solve_time=time.monotonic()-tic
            if not sat:
                self.save(path,'UNSAT',elapsed=time.monotonic()-start)
                print(json.dumps(dict(status='UNSAT',iteration=iteration,
                    seconds=time.monotonic()-start,variables=self.ids.top,clauses=len(self.cnf))),flush=True)
                return 'UNSAT'
            a=self.automaton(self.solver.get_model())
            if self.seed is None and nonempty_witness(a) is None:raise RuntimeError('nonempty CNF unsound')
            if self.seed is not None and not a.accepts(fold_integer(self.seed)):raise RuntimeError('seed CNF unsound')
            st={};bad=safety_counterexample(a,stats=st)
            cl={};edge=closure_counterexample(a,stats=cl)
            extra_negatives=[]
            if accelerate:
                # A finite actual palindrome hit proves exclusion, independently
                # of the orbit horizon used to discover that rejection witness.
                for witness in [nonempty_witness(a),edge]:
                    if witness is None:continue
                    src=canon(witness['source'])
                    if src in self.negative:continue
                    chain=chain_to_pal(src,120)
                    if chain is not None:
                        self.add_negative(src,chain)
                        extra_negatives.append(src)
            record=dict(iteration=iteration,solver_seconds=solve_time,
                negative=None if bad is None else bad['source'],
                implication=None if edge is None else [edge['source'],edge['target']],
                safety_states=st['visited'],closure_states=cl['visited'],
                elapsed=time.monotonic()-start,extra_negatives=extra_negatives)
            self.iterations.append(record)
            if bad is None and edge is None:
                self.save(path,'CERTIFICATE',trans=a.trans,ends=a.ends,
                    witness=nonempty_witness(a),elapsed=time.monotonic()-start)
                print(json.dumps(dict(status='CERTIFICATE',iteration=iteration)),flush=True)
                return 'CERTIFICATE'
            if bad is not None:
                if canon(bad['source']) not in extra_negatives:
                    if not self.add_negative(bad['source']):raise RuntimeError('repeated safety counterexample')
            if edge is not None:
                if not self.add_edge(edge['source'],edge['target']):raise RuntimeError('repeated closure counterexample')
            self.save(path,'UNDECIDED',last_trans=a.trans,last_ends=a.ends,elapsed=time.monotonic()-start)
            print(json.dumps(record),flush=True)
        self.save(path,'UNDECIDED',elapsed=time.monotonic()-start)
        return 'UNDECIDED'


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--states',type=int,default=3)
    ap.add_argument('--seed',type=int,default=196,help='0 requests any seed')
    ap.add_argument('--budget',type=float,default=1200)
    ap.add_argument('--solver',default='cadical195');ap.add_argument('--output',required=True)
    ap.add_argument('--no-warmup',action='store_true')
    ap.add_argument('--load',action='append',default=[]);ap.add_argument('--no-accelerate',action='store_true')
    args=ap.parse_args()
    l=Learner(args.states,args.seed or None,args.solver)
    for path in args.load:l.load_dataset(path)
    try:l.run(args.budget,Path(args.output),not args.no_warmup,not args.no_accelerate)
    finally:l.solver.delete()

if __name__=='__main__':main()
