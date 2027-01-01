"""Scoped QF_BV search for scalar-plateau interfaces. Uses system libz3 via ctypes.
Not a finite decimal seed or an all-width decision. A candidate must be replayed.
Recorded runs, all with the fixed reference trajectory defined below:
ab6 4 3 6 2 3500: unknown
abbb3 4 3 6 2 3500: unsat
ab6 5 3 6 4 3500: unknown
abbb3 5 3 6 4 3500: unknown
ab 4 2 6 2 2500: unsat
ab 6 2 6 2 2500: unknown
ab 8 2 6 2 2500: unknown
ab 4 2 6 4 2500: unsat
ab 6 2 6 4 2500: unknown
ab 8 2 6 4 2500: unknown
ab 6 2 6 0 2500: unsat
ab 6 2 6 18 2500: unsat
These are solver outcomes, not independently kernel-verified UNSAT certificates.
"""
import ctypes as ct
import sys,time
from collections import defaultdict
A='FFFGFFG';B='FFFGG'

def bv(n):return '(_ bv%d 5)'%n

def add(*s):return s[0] if len(s)==1 else '(bvadd %s %s)'%(s[0],add(*s[1:]))
def sub(a,b):return '(bvsub %s %s)'%(a,b)
def mul10(a):return '(bvmul '+bv(10)+' '+a+')'
def bound(a,n):return '(bvule '+a+' '+bv(n)+')'
def eq(a,b):return '(= '+a+' '+b+')'
def scalar(x):return 18-2*x+18*(x>=10)
def digit(x):return x-9*(x>=10)

def build(word,W,d,L,R,timeout):
    T=len(word);G=word.count('G');assert 0<=d<=G
    assert T%3==0 or R in (0,18)
    # Fix reference trajectory: distribute d unit moves across growth events.
    e=[];j=0
    for ch in word:
        a=j*d//G;j+=ch=='G';e.append(j*d//G-a)
    assert sum(e)==d
    Ls=[L];Rs=[R]
    for _ in word:Ls.append(scalar(Ls[-1]));Rs.append(scalar(Rs[-1]))
    assert Ls[-1]==L and Rs[-1]==R
    Ls.pop();Rs.pop()
    decl=[];ass=[]
    def var(n,maximum):
        decl.append('(declare-fun '+n+' () (_ BitVec 5))');ass.append(bound(n,maximum));return n
    S=[[var(f's{t}_{i}',18) for i in range(W)]for t in range(T)]
    lo=[[bv(int(Ls[t]>=10))]+[var(f'l{t}_{i}',1)for i in range(1,W+1)]for t in range(T)]
    hi=[[var(f'r{t}_{i}',1)for i in range(W)]+[bv(int(Rs[t]>=10))]for t in range(T)]
    U=[];V=[]
    for t in range(T):
        u=[];v=[]
        for i in range(W):
            a=var(f'u{t}_{i}',9);b=var(f'v{t}_{i}',9)
            ass.append(eq(a,sub(add(S[t][i],lo[t][i]),mul10(lo[t][i+1]))))
            ass.append(eq(b,sub(add(S[t][i],hi[t][i+1]),mul10(hi[t][i]))))
            u.append(a);v.append(b)
        U.append(u);V.append(v)
    def sx(t,i):return bv(Ls[t]) if i<0 else bv(Rs[t]) if i>=W else S[t][i]
    def ux(t,i):
        if i<0:return bv(digit(Ls[t]))
        if i==W:return sub(add(bv(Rs[t]),lo[t][W]),bv(10*(Rs[t]>=10)))
        if i>W:return bv(digit(Rs[t]))
        return U[t][i]
    def vx(t,i):
        if i< -1:return bv(digit(Ls[t]))
        if i==-1:return sub(add(bv(Ls[t]),hi[t][0]),bv(10*(Ls[t]>=10)))
        if i>=W:return bv(digit(Rs[t]))
        return V[t][i]
    for t,ch in enumerate(word):
        g=int(ch=='G');tt=(t+1)%T
        for i in range(-2,W+2):
            j=i+e[t]
            ass.append(eq(sx(tt,i),sub(sub(bv(18),ux(t,j)),vx(t,j-g))))
    # Every returning profile has alternating charge J=0 mod 11. For the
    # bounded collar with cut at 0, D_i=S_i-right for 0<=i<W.
    # This redundant filter is not needed for exactness of the local model.
    return '(set-option :timeout %d)\n(set-logic QF_BV)\n'%timeout+'\n'.join(decl)+'\n'+'\n'.join('(assert '+x+')' for x in ass)+'\n(check-sat)\n', e


def solve(text):
    z=ct.CDLL('libz3.so.4');p=ct.c_void_p
    z.Z3_mk_config.restype=p;z.Z3_mk_context.argtypes=[p];z.Z3_mk_context.restype=p
    z.Z3_del_config.argtypes=[p];z.Z3_del_context.argtypes=[p]
    z.Z3_eval_smtlib2_string.argtypes=[p,ct.c_char_p];z.Z3_eval_smtlib2_string.restype=ct.c_char_p
    cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg)
    a=z.Z3_eval_smtlib2_string(ctx,text.encode()).decode()
    z.Z3_del_context(ctx);return a.strip()

if __name__=='__main__':
    kind,W,d,L,R,ms=sys.argv[1:];W,d,L,R,ms=map(int,(W,d,L,R,ms))
    word=(A+B)*6 if kind=='ab6' else (A+B*3)*3 if kind=='abbb3' else (A+B)*3 if kind=='ab3' else A+B
    smt,e=build(word,W,d,L,R,ms)
    before=time.monotonic();ans=solve(smt)
    print(kind,'T',len(word),'G',word.count('G'),'W',W,'d',d,'tails',L,R,'status',ans,'secs',round(time.monotonic()-before,2),flush=True)
