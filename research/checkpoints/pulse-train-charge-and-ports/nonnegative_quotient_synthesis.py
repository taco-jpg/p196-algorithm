#!/usr/bin/env python3
"""Exact nonnegative +44 pulse quotient synthesis, not a Lean proof.
Run python3 nonnegative_quotient_synthesis.py check
or python3 nonnegative_quotient_synthesis.py WIDTH TIMEOUT_MS [K [START [ODD]]].
ODD=0: gaps 22,22,24; ODD=1: gaps 22,23,23.
Requires libz3.so.4 for synthesis; the exact pulse spacing check needs only Python.
A SAT model must be extracted and independently replayed; no SAT closure obtained.
"""
import ctypes as C
import sys

P=(10,10,9,8,10,14,6,2,6,8,6,2,6,14,10,8,9,10,10)
CLOCK='FFFGFFGFFFGG'

def walk(q,k,g):
    l=[k]; h=[0]*(len(q)+1); h[-1]=k
    for x in q:l.append((x+l[-1])//10)
    for i in range(len(q)-1,-1,-1):h[i]=(q[i]+h[i+1])//10
    u=[x+l[i]-10*l[i+1] for i,x in enumerate(q)]
    v=[x+h[i+1]-10*h[i] for i,x in enumerate(q)]
    b=6-3*k
    return l,h,u,v,[u[i]+(v[i-1] if i else b) if g else u[i]+v[i] for i in range(len(q))]

def phases():
    q=[6]*30+list(P)+[6]*50; init=q[:]; ans=[]
    for t,clock in enumerate(CLOCK):
        k=t%2; b=6-3*k; s=6+6*k; l,h,u,v,r=walk(q,k,clock=='G')
        ans.append(tuple(tuple(x-base for x in xs) for xs,base in ((q,s),(l,k),(h,k),(u,b),(v,b))))
        q=r
    assert q[2:]==init[:-2] and q[:2]==[6,6]
    return ans

def witness(a,d):
    return next((i for i in range(d,len(a)) if a[i] and a[i-d]),None)

def spacing_check():
    ps=phases()
    print('phase carry-support cardinalities:',[(sum(bool(x) for x in p[1]),sum(bool(x) for x in p[2])) for p in ps])
    assert sum(ps[0][0])==44
    assert all(any(x%2 for x in row[0]) for row in ps)
    spans=[max(max(i for i,v in enumerate(row[j]) if v)-min(i for i,v in enumerate(row[j]) if v)+1 for row in ps) for j in range(5)]
    assert spans==[22,22,22,23,23]
    for d in range(1,27):
        w=next(((t,side,i-30) for t,p in enumerate(ps) for side in (1,2) if (i:=witness(p[side],d)) is not None),None)
        if w:
            assert d<=21
            print(d,'FORBIDDEN, carry collision',w)
            continue
        assert d>=22
        for t,p in enumerate(ps):
            k=t%2
            for j,(base,top) in enumerate(((6+6*k,18),(k,1),(k,1),(6-3*k,9),(6-3*k,9))):
                a=p[j]
                for i in range(len(a)):
                    x=base+a[i]+(a[i-d] if i>=d else 0)
                    assert 0<=x<=top,(d,t,j,i,x)
        print(d,'OK pair')
    return ps

def synth():
    W=int(sys.argv[1]) if len(sys.argv)>1 else 26
    TIMEOUT=int(sys.argv[2]) if len(sys.argv)>2 else 15000
    T=408; e=W-18
    ODD=int(sys.argv[5]) if len(sys.argv)>5 else 0
    assert ODD in (0,1) and e-ODD>=2
    def anchor(a):return e-ODD*int(a%T==264)
    K=int(sys.argv[3]) if len(sys.argv)>3 else T
    START=int(sys.argv[4]) if len(sys.argv)>4 else 0
    assert 0<=START<T and 1<=K<=T-START and (K==T or START+K<T)
    ps=phases(); head=(1,2,5,11,2,5,10,1,2,4,9,10)
    def pulse(t,j,i,a=0):
        n,r=divmod(t,12)
        a0=ps[r][j]; x=i-anchor(a)-2*n+30
        return a0[x] if 0<=x<len(a0) else 0
    def train(t,j,i):
        return sum(pulse(t-a,j,i,a) for a in (-408,-276,-144,0,132,264) if a<=t)
    # BV5 exact on all relevant ranges: q+carry <=19; raw superposition
    # in [-12,30]; digit superposition in [-12,21]; no wrapped negative
    # satisfies the corresponding unsigned raw/digit bound.
    B=5
    bv=lambda x:f'(_ bv{x%(1<<B)} {B})'
    add=lambda a,b:f'(bvadd {a} {b})'
    sub=lambda a,b:f'(bvsub {a} {b})'
    bit=lambda b:f'(ite {b} {bv(1)} {bv(0)})'
    bo=lambda x:'true' if x else 'false'
    s=[f'(set-option :timeout {TIMEOUT})','(set-logic QF_BV)']
    def decl(name,sort):s.append(f'(declare-fun {name} () {sort})')
    def eq(a,b):s.append(f'(assert (= {a} {b}))')
    def rng(a,n):s.append(f'(assert (bvule {a} {bv(n)}))')
    def q(t,i):
        if i==0:return bv(head[t%12])
        if i==W:return bv(6+6*(t%2))
        return f'q{t%T}_{i}'
    def l(t,i):return 'false' if i==0 else f'l{t}_{i}'
    def h(t,i):return bo(CLOCK[t%12]=='G') if i==0 else bo(t%2) if i==W else f'h{t}_{i}'
    def u(t,i):return f'u{t}_{i}'
    def v(t,i):return f'v{t}_{i}'
    for t in range(START,START+K+(K<T and START+K<T)):
        for i in range(1,W):decl(q(t,i),f'(_ BitVec {B})');rng(q(t,i),18)
    for t in range(START,START+K):
        for i in range(1,W+1):decl(l(t,i),'Bool')
        for i in range(1,W):decl(h(t,i),'Bool')
        for i in range(W+1):
            decl(u(t,i),f'(_ BitVec {B})');rng(u(t,i),9)
            if i<W:decl(v(t,i),f'(_ BitVec {B})');rng(v(t,i),9)
    for t in range(START,START+K):
        k=t%2; g=CLOCK[t%12]=='G'; b=6-3*k
        for i in range(W):
            eq(u(t,i),sub(add(q(t,i),bit(l(t,i))),f'(ite {l(t,i+1)} {bv(10)} {bv(0)})'))
            eq(v(t,i),sub(add(q(t,i),bit(h(t,i+1))),f'(ite {h(t,i)} {bv(10)} {bv(0)})'))
        eq(u(t,W),add(bv(b-k),bit(l(t,W))))
        for i in range(W+1):
            for j,expr,top in [(0,q(t,i),18),(1,bit(l(t,i)),1),(2,bit(h(t,i)),1),(3,u(t,i),9)]+([(4,v(t,i),9)] if i<W else []):
                d=train(t,j,i)
                if d:
                    if j in (1,2):eq(expr,bv(k))
                    else:rng(add(expr,bv(d)),top)
        for i in range(W+1):
            high=(bv(1) if i==0 else v(t,i-1)) if g else (v(t,i) if i<W else bv(b))
            target=q(t+1,i)
            if t+1 in (132,264,408):
                d=pulse(0,0,i,t+1)
                if d:target=add(target,bv(d))
            eq(add(u(t,i),high),target)
    s.append('(check-sat)')
    z=C.CDLL('libz3.so.4'); p=C.c_void_p; cstr=C.c_char_p
    for name,ret,types in [('Z3_mk_config',p,[]),('Z3_mk_context',p,[p]),('Z3_eval_smtlib2_string',cstr,[p,cstr])]:
        f=getattr(z,name);f.restype=ret;f.argtypes=types
    cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg)
    print(f'width {W}, emission anchor {e}, time window [{START},{START+K}), {len(s)} SMT statements',flush=True)
    result=z.Z3_eval_smtlib2_string(ctx,'\n'.join(s).encode()).decode()
    print(result,flush=True)
    if result.strip()=='sat':
        query='(get-value ('+' '.join(q(START,i) for i in range(1,W))+'))'
        print(z.Z3_eval_smtlib2_string(ctx,query.encode()).decode(),flush=True)

if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='check':spacing_check()
    else:synth()
