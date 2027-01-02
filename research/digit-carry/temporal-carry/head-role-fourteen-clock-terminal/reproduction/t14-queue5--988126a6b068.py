#!/usr/bin/env python3
"""Exact minimal d5 queue emitter T14. Prepend5, terminal consumes2 relative
columns, actual width +3. One graph, no d grid. Args parity_alias.py T14_terminal.py."""
import importlib.util,sys,json,math
sys.set_int_max_str_digits(0)
sp=importlib.util.spec_from_file_location('head',sys.argv[2]);M=importlib.util.module_from_spec(sp);sp.loader.exec_module(M)
T,G,H,dec,phys=M.T,M.G,M.H,M.dec,M.phys;D=5;HC=set(M.headports());OP=[sorted({c[t] for c in HC}) for t in range(T)]
VMAX=100000;EMAX=2000000;WMAX=20000000
work=edges=0
class Cap(Exception):pass
def tick():
 global work
 work+=1
 if work>WMAX:raise Cap('work cap')
def ec():
 global edges
 edges+=1
 if edges>EMAX:raise Cap('edge cap')
def step(q,t,p,r):
 l0,h0,d0=dec(p);le,he,de=dec(r);l=[l0];h=[0]*6;h[-1]=he
 for x in q:l.append(int(x+l[-1]>=10))
 for i in range(4,-1,-1):h[i]=int(q[i]+h[i+1]>=10)
 if l[-1]!=le or h[0]!=h0:return None
 a=[(x+l[i])%10 for i,x in enumerate(q)];b=[(x+h[i+1])%10 for i,x in enumerate(q)]
 if G[t] and b[-1]!=de:return None
 y=tuple(a[i]+(b[i] if not G[t] else b[i-1] if i else d0) for i in range(D))
 cuts=(p,)+tuple(20*l[i]+10*h[i]+(b[i-1] if G[t] else 0) for i in range(1,D))+(r,)
 return y,cuts
CACHE={}
def opts(t,q):
 if (t,q) not in CACHE:
  Z=set()
  for p in OP[t]:
   for r in OP[t]:
    tick();z=step(q,t,p,r)
    if z is not None:Z.add(z)
  CACHE[t,q]=tuple(Z)
 return CACHE[t,q]
B=[];BI=set();SV=[];SI={};EA=[]
def state(s):
 if s not in SI:
  if len(SV)+len(B)>=VMAX:raise Cap('vertices')
  SI[s]=len(SV);SV.append(s);EA.append([])
 return SI[s]
def block(Q,C,I,O):
 key=Q,C,O
 if key in BI:return
 BI.add(key);assert C[0] in HC and C[-1] in HC
 u=state((C[-1],I));v=state((C[0],O));ec()
 if len(SV)+len(B)>=VMAX:raise Cap('blocks')
 i=len(B);B.append((Q,C,I,O,u,v));EA[u].append((v,i))
def enumerate_blocks():
 qs=[];cs=[]
 def dfs(t,q,I):
  if t==T:
   block(tuple(tuple(r[i] for r in qs) for i in range(D)),tuple(tuple(r[i] for r in cs) for i in range(D+1)),I,q);return
  qs.append(q)
  for y,c in opts(t,q):
   tick();cs.append(c);dfs(t+1,y,I);cs.pop()
  qs.pop()
 # Analytically forced last3 initial values: (0,0,10) or(9,9,10)
 for a in range(19):
  for b in range(19):
   for x in (0,9):
    I=(a,b,x,x,10);dfs(0,I,I)
def scc(E):
 n=len(E);rev=[[] for _ in E]
 for u,es in enumerate(E):
  for v,_ in es:rev[v].append(u)
 seen=set();order=[]
 for a in range(n):
  if a in seen:continue
  seen.add(a);W=[(a,0)]
  while W:
   u,i=W[-1]
   if i==len(E[u]):order.append(u);W.pop();continue
   W[-1]=(u,i+1);v=E[u][i][0]
   if v not in seen:seen.add(v);W.append((v,0))
 col=[-1]*n;groups=[]
 for a in reversed(order):
  if col[a]>=0:continue
  c=len(groups);W=[a];col[a]=c
  for u in W:
   for v in rev[u]:
    if col[v]<0:col[v]=c;W.append(v)
  groups.append(W)
 return col,groups
def term(Q,C,c):
 j=0;safe=False
 for t in range(T):
  tick();l,h,d=dec(C[j][t])
  if t==12:safe=c is not None and c>9
  if c is None:
   if h!=l:return None
   if G[t]:c=2*d
  else:
   if h!=int(c+l>=10):return None
   cd=(c+l)%10
   if G[t]:
    if j>=3 or Q[j][(t+1)%T]!=d+cd:return None
    j+=1;c=None
   else:c=2*cd
 assert j==3
 return c,safe
def consume(prev,new,go,c):
 P,PC,*_=B[prev];Q,C,*_=B[new];assert C[-1]==PC[0]
 qs=Q+P;cs=C[:-1]+PC;safe=True;first=None
 for j in range(D-1,-1,-1):
  if go:
   if first is None:first=j,c
   a=term(qs[j:j+3],cs[j:j+4],c)
   if a is None:return None
   c,h=a;safe &= h
  go=not go
 return go,c,safe,first
def path(a,b,E,S):
 W=[a];p={a:None}
 for u in W:
  if u==b:break
  for v,h in E[u]:
   if v in S and v not in p:p[v]=(u,v,h);W.append(v)
 assert b in p;R=[]
 while p[b] is not None:e=p[b];R.append(e);b=e[0]
 return R[::-1]
PV=[];PI={};PE=[]
def ps(s):
 if s not in PI:
  if len(PV)+len(SV)+len(B)>=VMAX:raise Cap('terminal vertices')
  PI[s]=len(PV);PV.append(s)
 return PI[s]
def buildprod():
 col,groups=scc(EA);cyc=[i for i,(_,_,_,_,u,v) in enumerate(B) if col[u]==col[v]]
 print(json.dumps({'blocks':len(B),'emitter_states':len(SV),'emitter_SCC':len(groups),'cyclic_blocks':len(cyc)}),flush=True)
 for i in cyc:
  for go in (False,True):
   for c in (None,)+tuple(range(0,19,2)):ps((i,go,c))
 for i,go,c in PV:
  u=B[i][-1];Z=set()
  for v,j in EA[u]:
   if col[u]!=col[v]:continue
   a=consume(i,j,go,c)
   if a is None:continue
   gg,cc,safe,_=a;z=ps((j,gg,cc)),safe
   if z not in Z:Z.add(z);ec()
  PE.append(list(Z))
def select():
 E=PE+[[] for _ in range(len(PV)-len(PE))]
 for req in (False,True):
  F=[[(v,h) for v,h in es if h or not req] for es in E];col,groups=scc(F)
  for u,es in enumerate(F):
   for v,h in es:
    if col[u]!=col[v]:continue
    if not req and not any(Q[12]>9 for Q in B[PV[v][0]][0]):continue
    return [(u,v,h)]+path(v,u,F,set(groups[col[u]]))
 return None
def raw(n):
 s=str(n);return tuple(int(s[i])+int(s[-1-i]) for i in range(len(s)//2)),None if len(s)%2==0 else 2*int(s[len(s)//2])
def cert(C):
 ids=[PV[v][0] for _,v,_ in C];k=len(ids);assert k%2==0
 spatial=ids[::-1];Q=[];CUT=[];O=[]
 for i in spatial:
  P,S,_,Y,_,_=B[i];Q.extend(P);CUT.extend(S[:-1]);O.extend(Y)
 L=len(Q);assert tuple(O)==tuple(Q[(i-D)%L][0] for i in range(L))
 for j,i in enumerate(spatial):assert B[i][1][-1]==B[spatial[(j+1)%k]][1][0]
 prev,go,c=PV[C[0][0]];j,c=consume(prev,ids[0],go,c)[3]
 end=(k-1)*D+j;start=0;nbody=next(n for n in range(L+D,2*L+D) if n%L==end)
 q=H[0]+tuple(Q[i%L][0] for i in range(nbody));c0=c;initial=q
 a=[min(9,x) for x in q];b=[x-y for x,y in zip(q,a)]
 seed=int(''.join(map(str,a+([] if c is None else [c//2])+b[::-1])));n=seed
 macros=math.lcm(k,L//2);Ttot=macros*T
 info={'seed':str(seed),'period_macros':macros,'period':Ttot,'pairs_gain':3*macros,'block_cycle':ids,'profiles':Q,'cuts':CUT,'center':c,'end':end,'body_width':nbody}
 if Ttot>2000:return {'status':'structural queue cycle found, literal replay cap UNKNOWN',**info}
 for j in range(macros):
  grown=0
  for t,g in enumerate(G):
   q=H[t]+tuple(Q[(start+i)%L][t] for i in range(nbody+grown));assert raw(n)==(q,c) and str(n)!=str(n)[::-1]
   assert (any(x>9 for x in q) or c is not None and c>9) and q[0]!=11
   old=c;Y,C,gg,_=phys(q,c);assert gg==g;n+=int(str(n)[::-1]);assert raw(n)==(Y,C)
   if g and old is not None:grown+=1
   c=C
   if t<T-1:assert Y==H[t+1]+tuple(Q[(start+i)%L][t+1] for i in range(nbody+grown))
  assert grown==3;nbody+=3;start=(start-D)%L;end=(end-2)%L
  q=H[0]+tuple(Q[(start+i)%L][0] for i in range(nbody));assert raw(n)==(q,c)
 assert start==0 and c==c0 and (nbody-info['body_width'])%L==0 and q[:len(initial)]==initial
 return {'status':'POSITIVE exact actual growing queue recurrence, independent formal proof pending',**info,'literal_final':str(n)}
def main():
 cap=None
 try:enumerate_blocks()
 except Cap as e:cap=str(e)
 try:buildprod()
 except Cap as e:cap=cap or str(e)
 C=select()
 if C is not None:print(json.dumps(cert(C)));return
 print(json.dumps({'status':'UNKNOWN '+cap if cap else 'COMPLETE no compatible d5 emitter/terminal cycle','blocks':len(B),'emitter_states':len(SV),'terminal_product':len(PV),'expanded':len(PE),'edges':edges,'work':work}))
if __name__=='__main__':main()
