"""Exact ordinary reverse-and-add circuits in CNF.

Pairwords are symmetric coefficient words, low coefficient first. A source
pairword determines its next ordinary integer exactly. Only actual normalized
digit inequalities are used to guard later phases. The source can be realized
canonically by an asymmetric legal splitter when a non-midpoint coefficient is
neither 0 nor 2*(base-1).

The decimal normalizer is an optimized Boolean circuit; base 2 is implemented
for an independent known-positive control. No infinite conclusion follows from
the finite synthesis calls themselves.
"""
from __future__ import annotations

import hashlib
import json
import resource
import threading
import time
from functools import reduce
from pysat.solvers import Solver


class Circuit:
    def __init__(self, solver='g4'):
        self.solver_name=solver
        self.solver=Solver(name=solver)
        self.nvars=1
        self.clauses=0
        self.digest=hashlib.sha256()
        self.gates={}
        self.clause([1])

    def close(self):
        self.solver.delete()

    def new(self):
        self.nvars+=1
        return self.nvars

    def clause(self, values):
        values=list(values)
        self.solver.add_clause(values)
        self.clauses+=1
        self.digest.update((' '.join(map(str,values))+' 0\n').encode())

    def equate(self,a,b):
        if a==b:return
        self.clause([-a,b]);self.clause([a,-b])

    def and_(self,a,b):
        if a==1:return b
        if b==1:return a
        if a==-1 or b==-1 or a==-b:return -1
        if a==b:return a
        key=('a',*sorted((a,b)))
        if key in self.gates:return self.gates[key]
        z=self.new();self.gates[key]=z
        self.clause([-a,-b,z]);self.clause([a,-z]);self.clause([b,-z])
        return z

    def or_(self,a,b):
        return -self.and_(-a,-b)

    def xor(self,a,b):
        if a==1:return -b
        if b==1:return -a
        if a==-1:return b
        if b==-1:return a
        if a==b:return -1
        if a==-b:return 1
        sign=-1 if (a<0)!=(b<0) else 1
        a,b=sorted((abs(a),abs(b)))
        key=('x',a,b)
        if key in self.gates:return sign*self.gates[key]
        z=self.new();self.gates[key]=z
        self.clause([-a,-b,-z]);self.clause([a,b,-z])
        self.clause([a,-b,z]);self.clause([-a,b,z])
        return sign*z

    def majority(self,a,b,c):
        if a==b:return a
        if a==c:return a
        if b==c:return b
        if a==-b:return c
        if a==-c:return b
        if b==-c:return a
        if a==1:return self.or_(b,c)
        if b==1:return self.or_(a,c)
        if c==1:return self.or_(a,b)
        if a==-1:return self.and_(b,c)
        if b==-1:return self.and_(a,c)
        if c==-1:return self.and_(a,b)
        key=('m',*sorted((a,b,c)))
        if key in self.gates:return self.gates[key]
        z=self.new();self.gates[key]=z
        self.clause([-a,-b,z]);self.clause([-a,-c,z]);self.clause([-b,-c,z])
        self.clause([a,b,-z]);self.clause([a,c,-z]);self.clause([b,c,-z])
        return z

    def any_(self, xs):
        return reduce(self.or_,xs,-1)

    def all_(self, xs):
        return reduce(self.and_,xs,1)

    def const(self, value, width):
        return tuple(1 if (value>>i)&1 else -1 for i in range(width))

    def eq_word(self,a,b):
        assert len(a)==len(b)
        for x,y in zip(a,b):self.equate(x,y)

    def neq_const(self, word, value):
        return self.any_(x if not (value>>i)&1 else -x for i,x in enumerate(word))

    def add(self,a,b):
        assert len(a)==len(b)
        if a==b:return (-1,)+tuple(a)
        carry=-1;out=[]
        for x,y in zip(a,b):
            out.append(self.xor(self.xor(x,y),carry))
            carry=self.majority(x,y,carry)
        return tuple(out)+(carry,)

    def eval_word(self, word, model):
        return sum((int(model[abs(x)]==(x>0))<<i) for i,x in enumerate(word))

    def solve(self, seconds):
        timer=threading.Timer(seconds,self.solver.interrupt)
        start=time.monotonic();timer.start()
        try:
            status=self.solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            self.solver.clear_interrupt()
        out={'status':('sat' if status is True else 'unsat' if status is False else 'unknown'),
             'solver_seconds':time.monotonic()-start,'timeout_seconds':seconds,
             'variables':self.nvars,'clauses':self.clauses,'formula_sha256':self.digest.hexdigest(),
             'max_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
             'solver':self.solver_name,'solver_stats':self.solver.accum_stats()}
        if status is None:out['reason']='interrupted at wall-time limit'
        if status:
            raw=self.solver.get_model();out['_model']={abs(x):x>0 for x in raw}
        return out


class PairwordEngine:
    def __init__(self, circuit, base=10):
        assert base in (2,10)
        self.c=circuit;self.base=base
        self.dw=1 if base==2 else 4
        self.pw=self.dw+1

    def digit(self):
        x=tuple(self.c.new() for _ in range(self.dw))
        if self.base==10:
            self.c.clause([-x[3],-x[2]])
            self.c.clause([-x[3],-x[1]])
        return x

    def digits(self,n):
        return [self.digit() for _ in range(n)]

    def coefficient(self):
        p=tuple(self.c.new() for _ in range(self.pw))
        if self.base==10:
            self.c.clause([-p[4],-p[3]])
            self.c.clause([-p[4],-p[2]])
            self.c.clause([-p[4],-p[1],-p[0]])
        else:self.c.clause([-p[1],-p[0]])
        return p

    def complement(self,d):
        if self.base==2:return (-d[0],)
        # 9-d for a valid four-bit decimal digit.
        return (-d[0],d[1],self.c.xor(d[2],d[1]),
                -self.c.xor(d[3],self.c.or_(d[2],d[1])))

    def column(self,p,cin):
        c=self.c
        if self.base==2:
            cout=c.or_(p[1],c.and_(p[0],cin))
            return (c.xor(p[0],cin),),cout
        ge10=c.or_(p[4],c.and_(p[3],c.or_(p[2],p[1])))
        is9=c.all_((p[3],-p[2],-p[1],p[0]))
        cout=c.or_(ge10,c.and_(is9,cin))
        # (p + cin - 10*cout) mod 16 = low4(p) + cin + 6*cout.
        d0=c.xor(p[0],cin);carry1=c.and_(p[0],cin)
        d1=c.xor(c.xor(p[1],cout),carry1);carry2=c.majority(p[1],cout,carry1)
        d2=c.xor(c.xor(p[2],cout),carry2);carry3=c.majority(p[2],cout,carry2)
        d3=c.xor(p[3],carry3)
        return (d0,d1,d2,d3),cout

    def symmetric(self, half, length):
        assert len(half)==(length+1)//2
        return list(half)+list(reversed(half[:-1] if length%2 else half))

    def template_pairword(self, B):
        # B is most significant first. Its source integer is B || complement(B).
        h=len(B)
        half=[self.c.add(self.complement(B[h-1-i]),B[i]) for i in range(h)]
        return half+list(reversed(half))

    def guard_source(self,pair):
        c=self.c
        c.clause([c.neq_const(pair[0],0)])
        if len(pair)%2:c.clause([-pair[len(pair)//2][0]])
        # The canonical legal splitter is asymmetric at any such coefficient.
        safe=[]
        for p in pair[:len(pair)//2]:
            safe.append(c.and_(c.neq_const(p,0),c.neq_const(p,2*(self.base-1))))
        c.clause(safe)

    def guard_digits(self,digits):
        c=self.c
        mismatches=[]
        for i in range(len(digits)//2):
            mismatches.extend(c.xor(x,y) for x,y in zip(digits[i],digits[-1-i]))
        c.clause(mismatches)
        c.clause(list(digits[-1]))

    def advance(self,pair,growth):
        c=self.c;carry=-1;digits=[]
        for p in pair:
            d,carry=self.column(p,carry);digits.append(d)
        c.equate(carry,1 if growth else -1)
        if growth:digits.append(c.const(1,self.dw))
        self.guard_digits(digits)
        n=len(digits)
        half=[c.add(digits[i],digits[n-1-i]) for i in range((n+1)//2)]
        return self.symmetric(half,n),digits

    def path(self,source,target,clock):
        assert len(target)==len(source)+sum(clock)
        self.guard_source(source)
        p=source;records=[]
        for g in clock:
            p,d=self.advance(p,g);records.append(d)
        for x,y in zip(p[:(len(p)+1)//2],target[:(len(target)+1)//2]):
            self.c.eq_word(x,y)
        return records


def canonical_split(pair,base):
    n=len(pair);ds=[0]*n
    assert pair==pair[::-1] and pair[0]>0
    for i in range(n//2):
        ds[n-1-i]=min(base-1,pair[i])
        ds[i]=pair[i]-ds[n-1-i]
    if n%2:
        assert pair[n//2]%2==0
        ds[n//2]=pair[n//2]//2
    assert ds[-1]>0 and all(0<=x<base for x in ds)
    return ds


def digit_value(ds,base):
    value=0
    for d in reversed(ds):value=value*base+d
    return value


def integer_digits(n,base):
    out=[]
    while n:out.append(n%base);n//=base
    return out or [0]


def verify_candidate_path(engine,circuit,source,target,records,model):
    base=engine.base
    src=[circuit.eval_word(p,model) for p in source]
    dst=[circuit.eval_word(p,model) for p in target]
    ds=canonical_split(src,base)
    assert ds!=ds[::-1]
    numbers=[digit_value(ds,base)]
    for row in records:
        n=numbers[-1];rev=digit_value(ds[::-1],base);n+=rev
        ds=integer_digits(n,base)
        predicted=[circuit.eval_word(d,model) for d in row]
        assert ds==predicted,('actual addition mismatch',ds,predicted)
        assert ds!=ds[::-1]
        numbers.append(n)
    assert [x+y for x,y in zip(ds,reversed(ds))]==dst
    return {'source_digits_lsb':canonical_split(src,base),
            'target_digits_lsb':ds,'numbers':list(map(str,numbers)),
            'source_pairword':src,'target_pairword':dst}
