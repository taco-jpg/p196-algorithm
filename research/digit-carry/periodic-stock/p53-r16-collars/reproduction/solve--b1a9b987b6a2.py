#!/usr/bin/env python3
"""Exact bit-vector fixed-width moving collar, P53 -> verified R16. No Lean claim.
Requires Python3 and system libz3. Run python3 solve.py 1 24 6000 4.
"""
import ctypes as C, ctypes.util, sys, multiprocessing as mp, re, time, os
L=(1,0,0,1,0,1,0,1,1,0,1,0)
FIRST=(11,2,4,8,17,12,6,13,7,16,14,10,1,6,12,5)
START=((11,30),(0,),(0,),(0,),tuple(range(10,20))+tuple(range(30,40)),(30,),(20,),(10,),(9,28),(30,),(30,),(30,),tuple(range(10))+tuple(range(20,30)),(0,),(10,),(20,))

def bv(n):return f'(_ bv{n} 5)'
def eq(a,b):return f'(= {a} {b})'
def add(a,b):return f'(bvadd {a} {b})'
def sub(a,b):return f'(bvsub {a} {b})'
def le(a,b):return f'(bvule {a} {bv(b)})'
def ten(a):return f'(ite (= {a} {bv(1)}) {bv(10)} {bv(0)})'
def And(*a):return '(and '+' '.join(a)+')'
def Or(*a):return '(or '+' '.join(a)+')'
def make(w,T=48,shift=0, control=False):
    a=['(set-logic QF_BV)']; vars=[]
    def var(p,t,i,b):
        x=f'{p}_{t}_{i}'; vars.append(x); a.append(f'(declare-fun {x} () (_ BitVec 5))'); a.append('(assert '+le(x,b)+')');return x
    def ass(x):a.append('(assert '+x+')')
    l=[[var('l',t,i,1) for i in range(w+1)] for t in range(T)]
    h=[[var('h',t,i,1) for i in range(w+1)] for t in range(T)]
    z=[[var('z',t,i,9) for i in range(w+1)] if t%4==0 else [] for t in range(T)]
    q=[[var('q',t,i,18) for i in range(w)] for t in range(T)]
    for t in range(T):
        g=t%4==0; r=(t+shift)%16; s=g and r in (4,12); p=L[t%12]; n=(t+1)%T
        ass(eq(l[t][0],bv(p)));ass(eq(h[t][0],bv(1-p)))
        if g:ass(eq(z[t][0],bv(9*(1-p) if s else 9*p)))
        for i in range(w):
            A=sub(add(q[t][i],l[t][i]),ten(l[t][i+1]));B=sub(add(q[t][i],h[t][i+1]),ten(h[t][i]))
            ass(le(A,9));ass(le(B,9))
            if not g: out=add(A,B)
            elif not s:ass(eq(z[t][i+1],B));out=add(A,z[t][i])
            else:ass(eq(A,z[t][i]));out=add(B,z[t][i+1])
            ass(eq(q[n][i],out))
        if control:
            ass(eq(l[t][-1],bv(p)));ass(eq(h[t][-1],bv(1-p)))
            if g:ass(eq(z[t][-1],bv(9*(1-p) if s else 9*p)))
            continue
        opts=[]
        for code in START[r]:
            ll,hh,zz=code//20,(code//10)%2,code%10
            cond=[eq(l[t][-1],bv(ll)),eq(h[t][-1],bv(hh))]
            if g:
                if s:
                    cond += [eq(z[t][-1],bv((FIRST[r]+ll)%10)),eq(B,bv(zz))]
                else:cond += [eq(z[t][-1],bv(zz))]
            opts.append(And(*cond))
        ass(Or(*opts))
    # Optional necessary global alternating charge. All frame alternatives have
    # identical boundary charge; proof in README. A growth step resets it.
    if not control and os.environ.get('CHARGE')=='1':
        E=(-1)**(w-1); D=[]
        for t in range(T):
            r=(t+shift)%16;p=L[t%12];g=t%4==0;s=g and r in (4,12);ds=set()
            for code in START[r]:
                ll,hh,zz=code//20,(code//10)%2,code%10
                if not g:d=1+E*(ll+hh)
                elif s:d=1-2*p+9*(1-p)+E*(hh-ll+(FIRST[r]+ll)%10)
                else:d=2*p-1+9*p+E*(ll-hh+zz)
                ds.add(d%11)
            assert len(ds)==1;D.append(ds.pop())
        R=[None]*T
        for t in range(T):
            if t%4==0:R[(t+1)%T]=D[t]
        for t in range(T):
            if t%4:R[(t+1)%T]=(2*R[t]+D[t])%11
        bits=(18*w+11).bit_length()+1
        def big(n):return f'(_ bv{n} {bits})'
        for t in range(T):
            # Shift by a multiple of 11 to keep the signed sum nonnegative.
            offset=11*((18*w+10)//11)
            terms=big(offset)
            for i in range(w):
                v=f'((_ zero_extend {bits-5}) {q[t][i]})'
                terms=f'({"bvadd" if i%2==0 else "bvsub"} {terms} {v})'
            ass(eq(f'(bvurem {terms} {big(11)})',big(R[t])))
    return '\n'.join(a),vars

def solve(args):
    w,T,shift,ms,control=args
    a,vs=make(w,T,shift,control)
    Z=C.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
    def bind(name,rest,*params):
        f=getattr(Z,name);f.restype=rest;f.argtypes=params;return f
    P=C.c_void_p;S=C.c_char_p
    mk=bind('Z3_mk_config',P);cfg=mk();bind('Z3_set_param_value',None,P,S,S)(cfg,b'timeout',str(ms).encode());ctx=bind('Z3_mk_context',P,P)(cfg);bind('Z3_del_config',None,P)(cfg)
    # Explicit QF_BV solver tactic; solver reads SMTLIB assertions.
    tac=bind('Z3_mk_tactic',P,P,S)(ctx,b'qfbv');bind('Z3_tactic_inc_ref',None,P,P)(ctx,tac)
    slv=bind('Z3_mk_solver_from_tactic',P,P,P)(ctx,tac);bind('Z3_solver_inc_ref',None,P,P)(ctx,slv)
    bind('Z3_solver_from_string',None,P,P,S)(ctx,slv,a.encode());start=time.monotonic();ans=bind('Z3_solver_check',C.c_int,P,P)(ctx,slv);elapsed=time.monotonic()-start
    reason='';model=''
    if ans==0:reason=bind('Z3_solver_get_reason_unknown',S,P,P)(ctx,slv).decode()
    if ans==1:
        m=bind('Z3_solver_get_model',P,P,P)(ctx,slv);model=bind('Z3_model_to_string',S,P,P)(ctx,m).decode()
        open(f'model-{w}-{T}-{shift}-{control}.txt','w').write(model)
        open(f'query-{w}-{T}-{shift}-{control}.smt2','w').write(a+'\n(check-sat)\n(get-model)\n')
    bind('Z3_del_context',None,P)(ctx)
    return w,T,shift,control,{1:'SAT',0:'UNKNOWN',-1:'UNSAT'}[ans],round(elapsed,3),reason

if __name__=='__main__':
    lo,hi,ms,workers=map(int,sys.argv[1:5]);T=int(sys.argv[5]) if len(sys.argv)>5 else 48
    jobs=[(3,T,0,ms,True)]+[(w,T,0,ms,False) for w in range(lo,hi+1)]
    with mp.Pool(workers) as pool:
        for r in pool.imap_unordered(solve,jobs):print(*r,flush=True)
