#!/usr/bin/env python3
"""Joint exterior/true center homogeneous-nine stock search.
No prescribed stock port profile or growth calendar. Positive even growth,
exact decimal carry equations, all temporal seams and physical center.
SAT candidate undergoes independent exact full-word and integer replay.
"""
from p196_mixed_center_smt import *
import json,sys

def build(T,E,W,timeout,fixed=None):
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
 def k(t):return f'k_{t}'
 def ck(t):return f'c_{t}'
 def d(t):return f'd_{t}'
 def v(s,t,i):return f'{s}_{t}_{i}'
 def gnum(t):return ite(g(t),num(1),num(0))
 def anti(t):return f'(bvsub {num(1)} {k(t)})'
 def sh(t):return AND(g(t),p(t))
 for t in range(T):
  bo(g(t),True);bo(p(t),True);var(k(t),1,True);var(ck(t),9,True);var(d(t),9)
  for side,N in [('e',E),('w',W)]:
   for i in range(N):
    var(v(side+'q',t,i),18,True);var(v(side+'a',t,i),9);var(v(side+'b',t,i),9)
   for i in range(N+1):var(v(side+'l',t,i),1);var(v(side+'h',t,i),1)
 ass(NOT(p(0)))
 ass(g(0))
 if fixed:
  for t in range(T):ass(g(t) if t%fixed==0 else NOT(g(t)))
 for t in range(T):
  n=(t+1)%T;ass(eq(p(n),f'(xor {p(t)} {g(t)})'))
  for side,N in [('e',E),('w',W)]:
   def q(t,i):return v(side+'q',t,i)
   def a(t,i):return v(side+'a',t,i)
   def b(t,i):return v(side+'b',t,i)
   def l(t,i):return v(side+'l',t,i)
   def h(t,i):return v(side+'h',t,i)
   if side=='e':
    ass(eq(l(t,0),num(0)));ass(eq(h(t,0),gnum(t)));ass(NOT(eq(q(t,0),num(0))))
    ass(eq(l(t,N),k(t)));ass(eq(h(t,N),anti(t)))
    imp(g(t),eq(b(t,N-1),mul(9,k(t))))
   else:
    ass(eq(l(t,0),k(t)));ass(eq(h(t,0),anti(t)))
    imp(sh(t),eq(a(t,0),mul(9,anti(t))))
    imp(NOT(p(t)),eq(l(t,N),h(t,N)))
    imp(AND(NOT(p(t)),g(t)),eq(ck(n),b(t,N-1)))
    imp(p(t),eq(plus(ck(t),ck(t),l(t,N)),plus(d(t),mul(10,h(t,N)))))
    imp(AND(p(t),NOT(g(t))),eq(ck(n),d(t)))
   for i in range(N):
    ass(eq(plus(q(t,i),l(t,i)),plus(a(t,i),mul(10,l(t,i+1)))))
    ass(eq(plus(q(t,i),h(t,i+1)),plus(b(t,i),mul(10,h(t,i)))))
    flat=plus(a(t,i),b(t,i))
    grow=plus(a(t,i),b(t,i-1) if i else (num(1) if side=='e' else mul(9,k(t))))
    inward=plus(b(t,i),a(t,i+1) if i+1<N else d(t))
    out=ite(g(t),grow if side=='e' else ite(p(t),inward,grow),flat)
    ass(eq(q(n,i),out))
  high=[f'(bvuge {v(s+"q",t,i)} {num(10)})' for s,N in [('e',E),('w',W)] for i in range(N)]
  high.append(AND(p(t),f'(bvuge {ck(t)} {num(5)})'))
  ass(OR(*high))
 lines.append('(check-sat)');return '\n'.join(lines),values

def parse_model(r):
 out={}
 for name,val in re.findall(r'\((\w+)\s+(#x[0-9a-f]+|#b[01]+|true|false)\)',r):
  out[name]=int(val[2:],16 if val.startswith('#x') else 2) if val.startswith('#') else int(val=='true')
 return out

def verify(T,E,W,model):
 def get(s,t,i=None):return model[f'{s}_{t}'+('' if i is None else f'_{i}')]
 G=[get('g',t) for t in range(T)];P=[get('p',t) for t in range(T)];K=[0]
 for g,p in zip(G,P):K.append(K[-1]+g*p)
 def row(t,count):
  h=[get('eq',t,i) for i in range(E)]+[9]*count+[get('wq',t,i) for i in range(W)]
  return h+([2*get('c',t)] if P[t] else [])+h[::-1]
 def normalize(q):
  d=[];c=0
  for v in q:c,a=divmod(v+c,10);d.append(a)
  if c:d.append(c)
  return d
 for r in [2,3,7,19]:
  for t in range(T):
   q=row(t,r+K[t]);d=normalize(q);qn=row((t+1)%T,r+K[t+1]);assert len(d)==len(q)+G[t];assert d!=d[::-1];assert [a+b for a,b in zip(d,d[::-1])]==qn,(t,q,qn)
  q=row(0,r);m=len(q)//2;low=[min(9,x) for x in q[:m]];high=[x-y for x,y in zip(q[:m],low)]
  if high[0]==0:high[0]=1;low[0]-=1
  ds=low+([q[m]//2] if len(q)%2 else [])+high[::-1]
  n=int(''.join(map(str,ds[::-1])));n+=int(str(n)[::-1]);seed=n
  for t in range(3*T):
   assert str(n)!=str(n)[::-1]
   n+=int(str(n)[::-1])
 print('PHYSICAL REPLAY PASSED',G,P,K,'seed example',seed,flush=True)
 return G,P,K

def solve(T,E,W,timeout,fixed):
 smt,values=build(T,E,W,timeout,fixed);cfg=mkcfg();ctx=mkctx(cfg);delcfg(cfg);start=time.monotonic()
 r=evalstr(ctx,smt.encode()).decode().strip();print(T,E,W,fixed,r,round(time.monotonic()-start,3),flush=True)
 if r=='sat':
  vals=evalstr(ctx,('(get-value ('+' '.join(values)+'))').encode()).decode();model=parse_model(vals);assert len(model)==len(values),(len(model),len(values),vals[:300]);print(vals,flush=True)
  verify(T,E,W,model);fn=f'/mnt/data/joint_{T}_{E}_{W}_{fixed}';open(fn+'.smt2','w').write(smt+'\n(get-value ('+' '.join(values)+'))\n');open(fn+'.json','w').write(json.dumps(model,indent=2))
 delctx(ctx);return r
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--T',type=int,default=12);ap.add_argument('--E',type=int,default=4);ap.add_argument('--W',type=int,default=4);ap.add_argument('--timeout',type=int,default=5000);ap.add_argument('--fixed',type=int);a=ap.parse_args();solve(a.T,a.E,a.W,a.timeout,a.fixed)
