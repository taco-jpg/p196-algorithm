#!/usr/bin/env python3
"""Exact fixed-center-width periodic cap synthesis with Z3 shared library.
A SAT result is a candidate for the all-k physical renewal, not a Lean proof.
"""
import ctypes as C, ctypes.util, sys, time, json, re
P=[1,0,1,0,0,1,0,1,0,1,1,0]; G=[0,0,1,0,0,0,1,0,0,0,1,0]
H0=[2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14]
def norm(q,c=0):
 d=[]
 for x in q:
  c,y=divmod(x+c,10); d.append(y)
 return d,c
def head(h):
 d,p=norm(h); e,g=norm(h[::-1],1-p);e=e[::-1]
 if g:d.append(9*(1-p));e.insert(0,1)
 b=[x+y for x,y in zip(d,e)]
 while b[-1]==9:b.pop()
 return b,p,g
H=[H0]
for t in range(12):
 h,p,g=head(H[-1]);assert (p,g)==(P[t],G[t]);H.append(h)
assert H.pop()==H0

def verify(rows):
 T=len(rows);k=2;seed=None
 for t,q in enumerate(rows):
  p,g=P[t%12],G[t%12];assert q==q[::-1] and all(0<=x<=18 for x in q)
  assert len(q)%2==0 or q[len(q)//2]%2==0
  d,c=norm(q,p);assert c==1-p
  if g:d.append(9*p)
  b=[x+y for x,y in zip(d,d[::-1])];s=g*(len(q)%2)
  if s:assert b[0]==b[-1]==9;b=b[1:-1]
  assert b==rows[(t+1)%T]
  h,h1=H[t%12],H[(t+1)%12];qfull=h+[9]*k+q+[9]*k+h[::-1];ds,carry=norm(qfull)
  if carry:ds.append(carry)
  assert carry==g
  n=int(''.join(map(str,ds[::-1])));r=int(str(n)[::-1]);assert n!=r
  if seed is None:seed=n
  k1=k+len(h)-len(h1)+s
  qnext=h1+[9]*k1+b+[9]*k1+h1[::-1]
  assert [x+y for x,y in zip(ds,ds[::-1])]==qnext
  assert sum(x*10**i for i,x in enumerate(qnext))==n+r
  assert k1>=2;k=k1
 assert k==2+sum(G[t%12]*(len(rows[t])%2) for t in range(T))>2
 return str(seed),k-2

def smt(T,m,parity,timeout):
 assert T%24==0
 E=[parity]
 for t in range(T):E.append(E[-1]^G[t%12])
 assert E[-1]==parity
 L=[2*m+e for e in E[:-1]]
 # 5-bit unsigned quantities; every sum in constraints <= 19.
 v=lambda x:f'(_ bv{x} 5)'
 def q(t,i):return f'q{t}_{min(i,L[t]-1-i)}'
 def d(t,i):return f'd{t}_{i}' if i<L[t] else v(9*P[t%12])
 def c(t,i):return v(P[t%12]) if i==0 else v(1-P[t%12]) if i==L[t] else f'c{t}_{i}'
 out=[f'(set-option :timeout {timeout})']
 def decl(x,bound):out.extend([f'(declare-const {x} (_ BitVec 5))',f'(assert (bvule {x} {v(bound)}))'])
 def eq(a,b):out.append(f'(assert (= {a} {b}))')
 for t in range(T):
  for j in range((L[t]+1)//2):decl(q(t,j),18)
  for j in range(L[t]):decl(d(t,j),9)
  for j in range(1,L[t]):decl(c(t,j),1)
  if E[t]:eq(f'(bvand {q(t,L[t]//2)} {v(1)})',v(0))
 for t in range(T):
  for j in range(L[t]):eq(f'(bvadd {q(t,j)} {c(t,j)})',f'(bvadd {d(t,j)} (bvmul {v(10)} {c(t,j+1)}))')
  g=G[t%12];shift=g*E[t];u=(t+1)%T;N=L[t]+g
  assert N-2*shift==L[u]
  if shift:eq(f'(bvadd {d(t,0)} {d(t,N-1)})',v(9))
  for j in range((L[u]+1)//2):eq(q(u,j),f'(bvadd {d(t,j+shift)} {d(t,N-1-j-shift)})')
 return '\n'.join(out),L

z=C.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
def bind(n,rest,*args):
 f=getattr(z,n);f.restype=rest;f.argtypes=list(args);return f
ptr=C.c_void_p;st=C.c_char_p
mkcfg=bind('Z3_mk_config',ptr);mkctx=bind('Z3_mk_context',ptr,ptr);delcfg=bind('Z3_del_config',None,ptr);delctx=bind('Z3_del_context',None,ptr)
mks=bind('Z3_mk_solver',ptr,ptr);inc=bind('Z3_solver_inc_ref',None,ptr,ptr);dec=bind('Z3_solver_dec_ref',None,ptr,ptr);load=bind('Z3_solver_from_string',None,ptr,ptr,st);check=bind('Z3_solver_check',C.c_int,ptr,ptr);why=bind('Z3_solver_get_reason_unknown',st,ptr,ptr);model=bind('Z3_solver_get_model',ptr,ptr,ptr);modelstr=bind('Z3_model_to_string',st,ptr,ptr)

def solve(T,m,e,ms):
 a,L=smt(T,m,e,ms);cfg=mkcfg();ctx=mkctx(cfg);delcfg(cfg);s=mks(ctx);inc(ctx,s);load(ctx,s,a.encode());t=time.monotonic();res=check(ctx,s);out=dict(T=T,m=m,parity=e,result={-1:'unsat',0:'unknown',1:'sat'}[res],seconds=round(time.monotonic()-t,3))
 if res==0:out['reason']=why(ctx,s).decode()
 if res==1:
  text=modelstr(ctx,model(ctx,s)).decode();vals={k:int(v,2) for k,v in re.findall(r'(q\d+_\d+)\s*->\s*#b([01]+)',text)}
  if not vals:raise RuntimeError(text[:1000])
  rows=[[vals[f'q{t}_{min(j,n-1-j)}'] for j in range(n)] for t,n in enumerate(L)];out['seed'],out['gain']=verify(rows);out['rows']=rows
 dec(ctx,s);delctx(ctx);return out
if __name__=='__main__':
 ms=int(sys.argv[1]) if len(sys.argv)>1 else 5000
 tasks=[(T,m,e) for T in (24,48,72,96) for m in (1,2,3,4,6,8,12,16) for e in (0,1)]
 if len(sys.argv)>2:tasks=[tuple(map(int,x.split(','))) for x in sys.argv[2:]]
 for T,m,e in tasks:
  x=solve(T,m,e,ms);print(json.dumps(x),flush=True)
  if x['result']=='sat':break
