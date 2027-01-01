#!/usr/bin/env python3
"""Joint synthesis of two independent periodic stocks, with free growth
calendar and variable allocation of each odd-growth folded column.
All boundaries and center use exact ordinary decimal normalization.
Requires p196_mixed_center_smt.py and p196_free_calendar_joint_smt.py.
"""
from p196_mixed_center_smt import *
from p196_free_calendar_joint_smt import parse_model
import json

def build(T,E,M,W,P,R,timeout,fixed=None,strict=True):
 lines=['(set-logic QF_BV)',f'(set-option :timeout {timeout})'];values=[]
 def ass(x):lines.append('(assert '+x+')')
 def var(s,lim,record=False):
  lines.append(f'(declare-fun {s} () (_ BitVec 5))');ass(le(s,lim))
  if record:values.append(s)
  return s
 def bo(s,record=False):
  lines.append(f'(declare-fun {s} () Bool)')
  if record:values.append(s)
  return s
 def NOT(s):return f'(not {s})'
 def AND(*s):return '(and '+' '.join(s)+')'
 def OR(*s):return '(or '+' '.join(s)+')' if s else 'false'
 def ite(x,y,z):return f'(ite {x} {y} {z})'
 def mul(k,x):return f'(bvmul {num(k)} {x})'
 def imp(a,b):ass(f'(=> {a} {b})')
 def g(t):return f'g_{t}'
 def p(t):return f'p_{t}'
 def d(t):return f'd_{t}'
 def c(t):return f'c_{t}'
 def z(t):return f'z_{t}'
 def j(s,t):return f'j{s}_{t}'
 def v(s,t,i):return f'{s}_{t}_{i}'
 def gn(t):return ite(g(t),num(1),num(0))
 def sh(t):return AND(g(t),p(t))
 def delta(s,t):return d(t) if s=='u' else AND(sh(t),NOT(d(t)))
 def rot(s,f,t,offset=0):
  N=P if s=='u' else R;r=v(s+f,t,(N-1+offset)%N)
  for i in reversed(range(N-1)):r=ite(eq(j(s,t),num(i)),v(s+f,t,(i+offset)%N),r)
  return r
 regions=[('e',E),('u',P),('m',M),('v',R),('w',W)]
 for t in range(T):
  bo(g(t),True);bo(p(t),True);bo(d(t),True);var(j('u',t),P-1,True);var(j('v',t),R-1,True);var(c(t),9,True);var(z(t),9)
  for side,N in regions:
   for i in range(N):
    var(v(side+'q',t,i),18,True);var(v(side+'a',t,i),9);var(v(side+'b',t,i),9)
   for i in range(N+(side not in 'uv')):var(v(side+'l',t,i),1);var(v(side+'h',t,i),1)
 ass(NOT(p(0)));ass(g(0));ass(eq(j('u',0),num(0)));ass(eq(j('v',0),num(0)))
 if strict:
  for side in 'uv':ass(OR(*(delta(side,t) for t in range(T))))
 if fixed:
  for t in range(T):ass(g(t) if t%fixed==0 else NOT(g(t)))
 for t in range(T):
  n=(t+1)%T;ass(eq(p(n),f'(xor {p(t)} {g(t)})'));imp(d(t),sh(t))
  for side,N in [('u',P),('v',R)]:
   ass(eq(j(side,n),ite(delta(side,t),ite(eq(j(side,t),num(N-1)),num(0),plus(j(side,t),num(1))),j(side,t))))
  for side,N in regions:
   periodic=side in 'uv'
   def q(t,i):return v(side+'q',t,i%N if periodic else i)
   def a(t,i):return v(side+'a',t,i%N if periodic else i)
   def b(t,i):return v(side+'b',t,i%N if periodic else i)
   def l(t,i):return v(side+'l',t,i%N if periodic else i)
   def h(t,i):return v(side+'h',t,i%N if periodic else i)
   if side=='e':
    ass(eq(l(t,0),num(0)));ass(eq(h(t,0),gn(t)));ass(NOT(eq(q(t,0),num(0))))
    ass(eq(l(t,N),v('ul',t,0)));ass(eq(h(t,N),v('uh',t,0)))
    imp(g(t),eq(b(t,N-1),v('ub',t,P-1)))
   elif side=='m':
    ass(eq(l(t,0),rot('u','l',t)));ass(eq(h(t,0),rot('u','h',t)))
    imp(d(t),eq(a(t,0),rot('u','a',t)))
    ass(eq(l(t,N),v('vl',t,0)));ass(eq(h(t,N),v('vh',t,0)))
    imp(AND(g(t),NOT(d(t))),eq(b(t,N-1),v('vb',t,R-1)))
   elif side=='w':
    ass(eq(l(t,0),rot('v','l',t)));ass(eq(h(t,0),rot('v','h',t)))
    imp(sh(t),eq(a(t,0),rot('v','a',t)))
    imp(NOT(p(t)),eq(l(t,N),h(t,N)))
    imp(AND(NOT(p(t)),g(t)),eq(c(n),b(t,N-1)))
    imp(p(t),eq(plus(c(t),c(t),l(t,N)),plus(z(t),mul(10,h(t,N)))))
    imp(AND(p(t),NOT(g(t))),eq(c(n),z(t)))
   for i in range(N):
    ass(eq(plus(q(t,i),l(t,i)),plus(a(t,i),mul(10,l(t,i+1)))))
    ass(eq(plus(q(t,i),h(t,i+1)),plus(b(t,i),mul(10,h(t,i)))))
    flat=plus(a(t,i),b(t,i))
    prev=b(t,i-1) if i or periodic else (num(1) if side=='e' else rot('u' if side=='m' else 'v','b',t,-1))
    grow=plus(a(t,i),prev)
    nxt=a(t,i+1) if i+1<N or periodic else (v('va',t,0) if side=='m' else z(t))
    inward=plus(b(t,i),nxt)
    out=ite(g(t),ite(p(t) if side=='w' else d(t),inward,grow) if side in 'mvw' else grow,flat)
    ass(eq(q(n,i),out))
  cells=[v(s+'q',t,i) for s,N in regions for i in range(N)]
  high=[f'(bvuge {x} {num(10)})' for x in cells];high.append(AND(p(t),f'(bvuge {c(t)} {num(5)})'))
  ass(OR(*high))
  nonbad=[AND(NOT(eq(x,num(0))),NOT(eq(x,num(11)))) for x in cells];nonbad.append(AND(p(t),NOT(eq(c(t),num(0)))))
  ass(OR(*nonbad))
 lines.append('(check-sat)');return '\n'.join(lines),values

def verify(T,E,M,W,P,R,model):
 def get(s,t,i=None):return model[f'{s}_{t}'+('' if i is None else f'_{i}')]
 G=[get('g',t) for t in range(T)];ep=[get('p',t) for t in range(T)];D=[get('d',t) for t in range(T)];K=[0];J=[0]
 for g,p,d in zip(G,ep,D):K.append(K[-1]+d);J.append(J[-1]+g*p-d)
 assert K[-1]%P==0 and J[-1]%R==0 and K[-1]+J[-1]>0
 assert all(get('ju',t)==K[t]%P and get('jv',t)==J[t]%R for t in range(T))
 def row(t,a,b):
  h=[get('eq',t,i) for i in range(E)]+[get('uq',t,i%P) for i in range(a)]+[get('mq',t,i) for i in range(M)]+[get('vq',t,i%R) for i in range(b)]+[get('wq',t,i) for i in range(W)]
  return h+([2*get('c',t)] if ep[t] else [])+h[::-1]
 def normalize(q):
  d=[];c=0
  for v in q:c,a=divmod(v+c,10);d.append(a)
  if c:d.append(c)
  return d
 for r,s in [(2,2),(2,7),(7,2),(13,19)]:
  for t in range(T):
   q=row(t,r*P+K[t],s*R+J[t]);d=normalize(q);qn=row((t+1)%T,r*P+K[t+1],s*R+J[t+1]);assert len(d)==len(q)+G[t];assert d!=d[::-1];assert [a+b for a,b in zip(d,d[::-1])]==qn,(t,q,qn)
  q=row(0,r*P,s*R);m=len(q)//2;low=[min(9,x) for x in q[:m]];high=[x-y for x,y in zip(q[:m],low)]
  if high[0]==0:high[0]=1;low[0]-=1
  ds=low+([q[m]//2] if len(q)%2 else [])+high[::-1]
  n=int(''.join(map(str,ds[::-1])));n+=int(str(n)[::-1]);seed=n
  for t in range(3*T):
   assert str(n)!=str(n)[::-1];n+=int(str(n)[::-1])
 print('PHYSICAL REPLAY PASSED',G,ep,D,K,J,'seed example',seed,flush=True)
 return G,ep,D,K,J

def solve(T,E,M,W,P,R,timeout,fixed,strict):
 smt,values=build(T,E,M,W,P,R,timeout,fixed,strict);cfg=mkcfg();ctx=mkctx(cfg);delcfg(cfg);start=time.monotonic()
 r=evalstr(ctx,smt.encode()).decode().strip();print(T,E,M,W,P,R,fixed,strict,r,round(time.monotonic()-start,3),flush=True)
 if r=='sat':
  vals=evalstr(ctx,('(get-value ('+' '.join(values)+'))').encode()).decode();model=parse_model(vals);assert len(model)==len(values),(len(model),len(values),vals[:300]);print(vals,flush=True)
  verify(T,E,M,W,P,R,model);fn=f'/mnt/data/dual_joint_{T}_{E}_{M}_{W}_{P}_{R}_{fixed}';open(fn+'.smt2','w').write(smt+'\n(get-value ('+' '.join(values)+'))\n');open(fn+'.json','w').write(json.dumps(model,indent=2))
 delctx(ctx);return r
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--T',type=int,default=12);ap.add_argument('--E',type=int,default=3);ap.add_argument('--M',type=int,default=2);ap.add_argument('--W',type=int,default=3);ap.add_argument('--P',type=int,default=1);ap.add_argument('--R',type=int,default=1);ap.add_argument('--timeout',type=int,default=5000);ap.add_argument('--fixed',type=int);ap.add_argument('--allow-zero',action='store_true');a=ap.parse_args();solve(a.T,a.E,a.M,a.W,a.P,a.R,a.timeout,a.fixed,not a.allow_zero)
