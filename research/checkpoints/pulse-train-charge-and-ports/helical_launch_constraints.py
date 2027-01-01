#!/usr/bin/env python3
"""Direct space-time synthesis for nonuniform gaps 26,26,28. Not a Lean proof.
Run python3 helical_launch_constraints.py WIDTH PARITY TIMEOUT_MS HORIZON.
HORIZON=480 requires complete cap return, shorter horizon tests a necessary prefix.
Uses installed libz3.so.4 through ctypes (no Python z3 package needed).
Two scalar cells anchor the ring's exact bidirectional carries.
F at the seam requires identical low carry. G permits a compensated low
carry mismatch precisely when q at the seam is not 9: the outgoing low
carry is then unchanged, and the new first tail pair must match exactly.
At q=9 a low mismatch changes outgoing low carry and the next tail pair,
so cannot be compensated by the cap. The incoming high carry is the
exact ring port, fixed by the first non-nine cell in the long genuine tail.
True head L0=0, H0=g; G prepends actual high digit 1. Fixed q0 trace follows
the elementary 12-clock head gate in README.md.
For any indefinitely matching cap of width <=8, enlarge to width 8 by
including ring cells. Shift phase-zero time by macros (spatial shifts 2)
to one of the two tested cut parities. Thus the width-8 prefix UNSATs
exclude all fixed cap widths <=8 for this specified nonuniform train,
not arbitrary caps, variable-width caps, other spacings or other pulses.

Observed in local runtime, Z3 (untrusted finite solver; no proof receipt):
W=4 both parities, K=480: UNSAT (relaxed seam)
W=6 both parities, K=36: UNSAT
W=8 both parities, K=36: UNSAT
W=10,12 both parities, K=36: UNKNOWN/time limit
No SAT launch or genuine infinite orbit found.
"""
import ctypes as C, sys
P=(10,10,9,8,10,14,6,2,6,8,6,2,6,14,10,8,9,10,10)
CLOCK='FFFGFFGFFFGG'
def carries(a,k0,k1):
    l=[k0];u=[];h=[0]*(len(a)+1);v=[0]*len(a);h[-1]=k1
    for q in a:
        z=q+l[-1];u.append(z%10);l.append(z//10)
    for i in range(len(a)-1,-1,-1):
        z=a[i]+h[i+1];v[i]=z%10;h[i]=z//10
    return l,h,u,v
W=int(sys.argv[1]);parity=int(sys.argv[2])
timeout=int(sys.argv[3]) if len(sys.argv)>3 else 12000
p=80;T=480;K=int(sys.argv[4]) if len(sys.argv)>4 else T
assert W>=1 and parity in (0,1) and 1<=K<=T
a=[6]*p
for center in (parity,26+parity,52+parity):
    for j,q in enumerate(P):a[(center+j-len(P)//2)%p]=q
initial=a[:];r=[]
axis2=2*(26+parity)
for t in range(T):
    k=t%2;g=CLOCK[t%12]=='G'
    assert all(a[i]==a[(axis2-i)%p] for i in range(p))
    if axis2%2==0:assert a[(axis2//2)%p]%2==0
    j=next(i for i,q in enumerate(a) if q==6+6*k and a[i-1]==q)
    aa=a[j:]+a[:j]
    l,h,u,v=carries(aa,k,k)
    def at(z,i):return z[(i-j)%p]
    r.append((at(l,0),at(h,0),at(v,-1),a[0],at(u,0)))
    a=[at(u,i)+(at(v,i-1) if g else at(v,i)) for i in range(p)]
    axis2+=g
assert a==initial
z=C.CDLL('libz3.so.4')
def fn(name,restype,args):
    f=getattr(z,name);f.restype=restype;f.argtypes=args;return f
P_=C.c_void_p;S=C.c_char_p
cfg=fn('Z3_mk_config',P_,[])()
ctx=fn('Z3_mk_context',P_,[P_])(cfg)
ev=fn('Z3_eval_smtlib2_string',S,[P_,S])
s=[f'(set-option :timeout {timeout})','(set-logic QF_BV)']
head=(1,2,5,11,2,5,10,1,2,4,9,10)
def b(x):return f'(_ bv{x} 5)'
def bo(x):return 'true' if x else 'false'
def q(t,i):return b(head[t%12]) if i==0 else f'q{t}_{i}' if K<T else f'q{t%T}_{i}'
def l(t,i):return 'false' if i==0 else f'l{t}_{i}'
def h(t,i):return bo(CLOCK[t%12]=='G') if i==0 else bo(r[t][1]) if i==W else f'h{t}_{i}'
def eq(a,b):s.append(f'(assert (= {a} {b}))')
def num(c):return f'(ite {c} {b(1)} {b(0)})'
def add(a,b):return f'(bvadd {a} {b})'
def out(q,c,co):return f'(bvsub {add(q,num(c))} (ite {co} {b(10)} {b(0)}))'
for t in range(K+(K<T)):
    s.append(f'(declare-fun {l(t,W)} () Bool)')
    for i in range(1,W):
        s.append(f'(declare-fun {q(t,i)} () (_ BitVec 5))')
        s.append(f'(assert (bvule {q(t,i)} {b(18)}))')
        s.append(f'(declare-fun {l(t,i)} () Bool)')
        s.append(f'(declare-fun {h(t,i)} () Bool)')
for t in range(K):
    g=CLOCK[t%12]=='G'
    for i in range(W):
        eq(l(t,i+1),f'(bvuge {add(q(t,i),num(l(t,i)))} {b(10)})')
        eq(h(t,i),f'(bvuge {add(q(t,i),num(h(t,i+1)))} {b(10)})')
        u=out(q(t,i),l(t,i),l(t,i+1))
        v=out(q(t,i),h(t,i+1),h(t,i)) if not g else (b(1) if i==0 else out(q(t,i-1),h(t,i),h(t,i-1)))
        eq(q(t+1,i),add(u,v))
    if not g or r[t][3]==9: eq(l(t,W),bo(r[t][0]))
    if g:
        old=b(r[t][3]);carry=f'(bvuge {add(old,num(l(t,W)))} {b(10)})'
        u=out(old,l(t,W),carry);v=out(q(t,W-1),h(t,W),h(t,W-1))
        eq(add(u,v),b(r[t][4]+r[t][2]))
s+=['(check-sat)']
print('W',W,'parity',parity,'K',K,'bytes',sum(map(len,s)),flush=True)
status=ev(ctx,'\n'.join(s).encode()).decode().strip()
print(status,flush=True)
if status=='sat':
    print(ev(ctx,('(get-value ('+' '.join(q(0,i) for i in range(W))+'))').encode()).decode(),flush=True)
