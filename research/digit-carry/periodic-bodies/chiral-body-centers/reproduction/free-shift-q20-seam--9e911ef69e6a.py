#!/usr/bin/env python3
"""Free shift Q20 / robust p3 interface candidate generator; exact QF_BV.
Python 3 + system libz3.so.4. Not a Lean certificate.
"""
import ctypes as ct,sys
z=ct.CDLL('libz3.so.4')
z.Z3_mk_config.restype=ct.c_void_p
z.Z3_mk_context.argtypes=[ct.c_void_p];z.Z3_mk_context.restype=ct.c_void_p
z.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p]
z.Z3_eval_smtlib2_string.restype=ct.c_char_p
z.Z3_del_context.argtypes=[ct.c_void_p];z.Z3_del_config.argtypes=[ct.c_void_p]
def solve(s,model=False):
    cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg)
    v=z.Z3_eval_smtlib2_string(ctx,s.encode()).decode()
    if model and v.strip()=='sat':v+='\n'+z.Z3_eval_smtlib2_string(ctx,b'(get-model)').decode()
    z.Z3_del_context(ctx);return v
B=lambda x:f'(_ bv{x} 5)'
ADD=lambda a,b:f'(bvadd {a} {b})'
SUB=lambda a,b:f'(bvsub {a} {b})'
C=lambda x:f'(ite {x} {B(1)} {B(0)})'
TEN=lambda x:f'(ite {x} {B(10)} {B(0)})'
def bulk(q):
 p=len(q);l=h=0
 for x in q:l=(x+l)//10
 for x in reversed(q):h=(x+h)//10
 L=[];H=[0]*p;X=[];Y=[0]*p
 for x in q:L.append(l);l,r=divmod(x+l,10);X.append(r)
 for i in range(p-1,-1,-1):h,Y[i]=divmod(q[i]+h,10);H[i]=h
 return q,L,H,X,Y
def timeline(q,T):
 out=[]
 for t in range(T+1):
  x=bulk(q);out.append(x);q=[x[3][i]+x[4][(i-(t%2==0))%len(q)] for i in range(len(q))]
 return out
def gen(W,T=80,timeout=10000,fixed=None):
 assert T==80
 A=['(set-logic QF_BV)',f'(set-option :timeout {timeout})']
 w=[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13]
 O=timeline([w[(i-39)%20] for i in range(20)],T);I=timeline([9,0,18],T)
 gain=T//4
 assert O[T][0]==O[0][0]
 assert all(not(q[j]==9 and q[(j+1)%len(q)]==9) for q,*_ in O+I for j in range(len(q)))
 assert all(I[T][0][(j+gain)%3]==I[0][0][j] for j in range(3))
 def a(t):return f'a_{t}'
 def b(t):return f'b_{t}'
 def d(t):return f'd_{t}'
 def s(t):return f's_{t}'
 def Z(x):return f'(_ bv{x} 8)'
 def name(k,t,i):return f'{k}_{t}_{i+3}'
 def q(t,i):return name('q',0 if t==T and 0<=i<W else t,i)
 def l(t,i):return name('l',t,i)
 def h(t,i):return name('h',t,i)
 def E(x,y):A.append(f'(assert (= {x} {y}))')
 def D(x,typ):A.append(f'(declare-const {x} {typ})')
 def lookup(arr,phase,i,boolv=False):
  p=len(arr);v=lambda j: ('true' if arr[(j+i)%p] else 'false') if boolv else B(arr[(j+i)%p])
  r=v(p-1)
  for j in range(p-2,-1,-1):r=f'(ite (= {phase} {B(j)}) {v(j)} {r})'
  return r
 for t in range(T+1):
  D(a(t),'(_ BitVec 5)');D(b(t),'(_ BitVec 5)');D(s(t),'(_ BitVec 8)')
  A += [f'(assert (bvult {a(t)} {B(20)}))',f'(assert (bvult {b(t)} {B(3)}))',f'(assert (bvule {s(t)} {Z(gain)}))']
  for i in range(-3,W+3):
   if t==T and 0<=i<W:continue
   D(q(t,i),'(_ BitVec 5)')
   if i<0:E(q(t,i),lookup(O[t][0],a(t),i))
   elif i>=W:E(q(t,i),lookup(I[t][0],b(t),i))
   else:A.append(f'(assert (bvule {q(t,i)} {B(18)}))')
  if t==T:continue
  D(d(t),'Bool')
  if t%2:E(d(t),'false')
  for i in range(-3,W+4):D(l(t,i),'Bool');D(h(t,i),'Bool')
  E(l(t,-3),lookup(O[t][1],a(t),-3,True));E(h(t,W+3),lookup(I[t][2],b(t),W+3,True))
  for i in range(-3,W+3):
   E(l(t,i+1),f'(bvuge {ADD(q(t,i),C(l(t,i)))} {B(10)})')
   E(h(t,i),f'(bvuge {ADD(q(t,i),C(h(t,i+1)))} {B(10)})')
 for t in range(T):
  E(a(t+1),f'(ite {d(t)} (ite (= {a(t)} {B(19)}) {B(0)} {ADD(a(t),B(1))}) {a(t)})')
  E(b(t+1),f'(ite {d(t)} (ite (= {b(t)} {B(2)}) {B(0)} {ADD(b(t),B(1))}) {b(t)})')
  E(s(t+1),f'(bvadd {s(t)} (ite {d(t)} {Z(1)} {Z(0)}))')
  g=int(t%2==0)
  def lo(i):return SUB(ADD(q(t,i),C(l(t,i))),TEN(l(t,i+1)))
  def hi(i):return SUB(ADD(q(t,i),C(h(t,i+1))),TEN(h(t,i)))
  for i in range(-2,W+2):
   y=ADD(lo(i),hi(i-g));y1=ADD(lo(i+1),hi(i+1-g))
   E(q(t+1,i),f'(ite {d(t)} {y1} {y})' if g else y)
 E(s(0),Z(0));E(s(T),Z(gain));E(a(T),a(0));E(b(T),f'(bvurem {ADD(b(0),B(gain%3))} {B(3)})')
 if fixed is not None:E(a(0),B(fixed[0]));E(b(0),B(fixed[1]))
 A.append('(check-sat)')
 return '\n'.join(A)
if __name__=='__main__':
 W=int(sys.argv[1]);ms=int(sys.argv[2]) if len(sys.argv)>2 else 10000
 fixed=tuple(map(int,sys.argv[3:5])) if len(sys.argv)>4 else None
 s=gen(W,80,ms,fixed);r=solve(s,True)
 print(f'W={W} T=80 timeout={ms} fixed={fixed}: {r.splitlines()[0]}',flush=True)
 if r.startswith('sat'):
  open(f'free_shift_{W}.smt2','w').write(s);open(f'free_shift_{W}.model','w').write(r);print(r)
