"""Exact bit-vector center-return / relaxed strip audit. Requires libz3.so.4.
Usage: python3 audit.py {center|front|strip} K parity timeout_ms
UNSAT is a computational result, not a Lean kernel certificate.
"""
import ctypes as C
import sys

mode, K, parity, timeout = sys.argv[1], *map(int, sys.argv[2:])
assert mode in ('center', 'front', 'strip') and K >= 1 and parity in (0,1)
if mode != 'center':
    assert K >= 4
z = C.CDLL('libz3.so.4')
def f(name, restype, *argtypes):
    p = getattr(z,name)
    p.restype = restype
    p.argtypes = argtypes
    return p
ptr = C.c_void_p
cfg = f('Z3_mk_config',ptr)()
ctx = f('Z3_mk_context',ptr,ptr)(cfg)
evaluate = f('Z3_eval_smtlib2_string',C.c_char_p,ptr,C.c_char_p)
A = list(map(int,'010010101101'))*2
G = [0,1,0,0]*6
T = 24
S = ['(set-logic QF_BV)',f'(set-option :timeout {timeout})']
def bv(x): return f'(_ bv{x} 5)'
def decl(v,typ='(_ BitVec 5)'):
    S.append(f'(declare-fun {v} () {typ})')
    return v
def ass(x): S.append('(assert '+x+')')
def eq(x,y): ass(f'(= {x} {y})')
def add(x,y): return f'(bvadd {x} {y})'
def carry(q,b): return f'(bvuge {add(q,b)} {bv(10)})'
def bit(b): return f'(ite {b} {bv(1)} {bv(0)})'
def digit(q,b,o): return f'(bvsub {add(q,b)} (ite {o} {bv(10)} {bv(0)}))'
Q=[]; Cs=[]; m=K; p=parity
for t in range(T+1):
    q=[decl(f'q{t}_{i}') for i in range(m)]
    Q.append(q)
    for x in q: ass(f'(bvule {x} {bv(18)})')
    c=decl(f'c{t}') if p and mode!='strip' else None
    Cs.append(c)
    if c: ass(f'(and (bvule {c} {bv(18)}) (= ((_ extract 0 0) {c}) #b0))')
    if t<T and G[t] and mode!='strip':
        m+=p; p=1-p
for t in range(T):
    q=Q[t]; m=len(q); c=Cs[t]; new=Q[t+1]; cn=Cs[t+1]; a=A[t]; g=G[t]
    L=[str(a==1).lower()]+[decl(f'l{t}_{i}','Bool') for i in range(1,m+1)]
    H=[str(a==0).lower()]+[decl(f'h{t}_{i}','Bool') for i in range(1,m+1)]
    X=[]; Y=[]
    for i,x in enumerate(q):
        eq(L[i+1],carry(x,bit(L[i])))
        eq(H[i],carry(x,bit(H[i+1])))
        X.append(digit(x,bit(L[i]),L[i+1]))
        Y.append(digit(x,bit(H[i+1]),H[i]))
    if mode!='strip':
        if c:
            eq(H[m],carry(c,bit(L[m])))
            Cmid=digit(c,bit(L[m]),H[m])
        else:
            eq(H[m],L[m]); Cmid=None
    for i in range(m):
        eq(new[i],add(X[i],(bv(9*a) if i==0 else Y[i-1]) if g else Y[i]))
    if mode!='strip':
        if g:
            if c: eq(new[-1],add(Cmid,Y[-1]))
            else: eq(cn,add(Y[-1],Y[-1]))
        elif c: eq(cn,add(Cmid,Cmid))
for i in range(3): eq(Q[-1][i],bv(9))
for x,y in zip(Q[0],Q[-1][3:]): eq(x,y)
if Cs[0]: eq(Cs[0],Cs[-1])
if mode!='center':
    J=[decl(f'j{t}') for t in range(T+1)]
    eq(J[0],bv(0)); eq(J[-1],bv(3))
    for t,j in enumerate(J):
        a=A[t%T]; opts=[]
        for k in range(4):
            terms=[f'(= {j} {bv(k)})']+[f'(= {Q[t][i]} {bv(9)})' for i in range(k)]
            terms.append(f'(bvult {Q[t][k]} {bv(9)})' if a else f'(bvugt {Q[t][k]} {bv(9)})')
            opts.append('(and '+' '.join(terms)+')')
        ass('(or '+' '.join(opts)+')')
        if t<T:
            if G[t]: eq(j,J[t+1])
            else: ass(f'(bvule {j} {J[t+1]})')
S+=['(check-sat)']
r=evaluate(ctx,'\n'.join(S).encode()).decode()
print(r,flush=True)
if r.strip()=='sat':
    print(evaluate(ctx,('(get-value ('+' '.join(Q[0]+([Cs[0]] if Cs[0] else []))+'))').encode()).decode(),flush=True)
