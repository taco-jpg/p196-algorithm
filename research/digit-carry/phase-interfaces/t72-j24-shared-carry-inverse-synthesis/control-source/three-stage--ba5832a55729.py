#!/usr/bin/env python3
"""Three physical predecessor stages FGF at t=69,70,71; all protected frames.
Uses exact folded digit arithmetic with genuine overflow and true terminal.
"""
from itertools import product
from pathlib import Path
from collections import defaultdict
import ast,re,random
src=Path('original.cpp').read_text()
def table(name):return ast.literal_eval(re.search(r'const vector<vector<int>> '+name+r'=(.*?);',src,re.S)[1].replace('{','[').replace('}',']'))
B,U,V=map(table,['B','U','V'])
length=lambda t:640+(t+1)//2
G=(0,1,0);T=69
cut=[199,199,198,198,197,197,196,196,195,195,194,194,193,193,192,191,189,189,188,188,187,186,184,184,183,183,182,181,179,179,178,178,177,176,174,174,173,173,172,171,169,169,168,168,167,166,164,164,163,163,162,161,159,159,158,158,157,156,154,154,153,153,152,151,149,149,148,148,147,146,144,144,143]
def core(t):
 v=V[t%6];s=2+(t+1)//2;k=2+s//6;buf=[v[(t%3+i)%3] for i in range(90-t)];return buf+v*k+(v*2)[:s%6]+v[::-1]*k+buf[::-1]
def known(t,i):
 if i<cut[t]:return (B[t%8]+U[t%8]*8)[i]
 if i>=223+t:return core(t)[i-(223+t)]
 return -1
states=list(product(range(4),range(40),range(4)));idx={s:i for i,s in enumerate(states)}
init=idx[(0,11,0)];assert len(states)==640
# digit state codes: nongrowing 2*a+b; growing 10*(2*a+b)+h.
def loc(g,s,x):
 a,b=divmod(s//10 if g else s,2);h=s%10 if g else 0;A,l=divmod(x+a,10)
 for Bp in range(2):
  bo,H=divmod(x+Bp,10)
  if bo==b:yield l+(h if g else H),((A*2+Bp)*10+H if g else A*2+Bp)
# Stored labelled edges preserve source/intermediate coefficients for protected frame tests.
edges=[[[] for _ in range(19)] for _ in states]
for i,(s0,s1,s2) in enumerate(states):
 for x in range(19):
  for z,n0 in loc(0,s0,x):
   for w,n1 in loc(1,s1,z):
    for y,n2 in loc(0,s2,w):edges[i][y].append((idx[n0,n1,n2],x,z,w))
trans=[[sum(1<<q for q in set(r[0] for r in edges[i][y])) for y in range(19)] for i in range(640)]
print('three-stage states',len(states),'distinct unprotected edges',sum(t.bit_count() for row in trans for t in row),flush=True)
def compatible(r,k):return all(a<0 or a==b for a,b in zip(k,r[1:]))
def term(i,y,k):
 s0,s1,s2=states[i];a,b=divmod(s0,2)
 for x in range(0,19,2):
  if k[0]>=0 and x!=k[0]:continue
  c,d=divmod(x+a,10)
  if c!=b:continue
  z=2*d
  if k[1]>=0 and z!=k[1]:continue
  a1,b1=divmod(s1//10,2);c1,d1=divmod(z+a1,10)
  if c1!=b1:continue
  w=d1+s1%10
  if k[2]>=0 and w!=k[2]:continue
  for y1,n2 in loc(0,s2,w):
   if y==y1 and n2//2==n2%2:return True
 return False
def advance(m,y,k=(-1,-1,-1)):
 out=0
 while m:
  bit=m&-m;m-=bit;i=bit.bit_length()-1
  if k==(-1,-1,-1):out|=trans[i][y]
  else:
   for r in edges[i][y]:
    if compatible(r,k):out|=1<<r[0]
 return out
def retreat(m,y,k):
 out=0
 for i in range(640):
  if k==(-1,-1,-1):
   if trans[i][y]&m:out|=1<<i
  elif any((m>>r[0])&1 and compatible(r,k) for r in edges[i][y]):out|=1<<i
 return out
ks=lambda i:tuple(known(t,i) for t in range(69,72))
prefix=B[0]+U[0]*8;suffix=V[0]*38+[10];assert len(prefix)==199 and len(suffix)==115
m=1<<init
for i,y in enumerate(prefix):m=advance(m,y,ks(i))
e=sum(1<<i for i in range(640) if term(i,suffix[-1],ks(337)))
for i,y in reversed(list(enumerate(suffix[:-1],223))):e=retreat(e,y,ks(i))
print('all protected start states',m.bit_count(),'accept states',e.bit_count(),flush=True)
# Physical trajectory controls: exact full target, not a forced return.
def full(j):
 a=prefix+j+V[0]*32;return a+[10,10]+a[::-1]
def step(w):
 d=[];c=0
 for x in w:c,y=divmod(x+c,10);d.append(y)
 if c:d.append(c)
 return [a+b for a,b in zip(d,d[::-1])]
rng=random.Random(196)
for z in range(32):
 w=full([rng.randrange(19) for _ in range(24)])
 for t in range(69):w=step(w)
 rows=[w]
 for t in range(3):rows.append(step(rows[-1]))
 x=1<<init
 for i,y in enumerate(rows[-1][:337]):x=advance(x,y,tuple(r[i] for r in rows[:-1]));assert x
 assert any(x>>i&1 and term(i,rows[-1][337],tuple(r[337] for r in rows[:-1])) for i in range(640))
 for t,r in enumerate(rows[:-1],69):assert all(known(t,i)<0 or r[i]==known(t,i) for i in range((len(r)+1)//2))
print('32 physical traces pass all stages and true center',flush=True)
# Count unique J words by deterministic subset transitions.
counts={m:1};memo={}
for k in range(24):
 new=defaultdict(int)
 for s,n in counts.items():
  if s not in memo:memo[s]=tuple(advance(s,y) for y in range(19))
  for q in memo[s]:
   if q:new[q]+=n
 counts=new;print(k+1,len(counts),flush=True)
answer=sum(n for s,n in counts.items() if s&e)
print('three-stage all-protected exact distinct words',answer,'fraction',answer/19**24,flush=True)
with open('nfa3.txt','w') as f:
 print(' '.join(str(i) for i in range(640) if m>>i&1),file=f);print(' '.join(str(i) for i in range(640) if e>>i&1),file=f)
 for s in range(640):
  for y in range(19):
   q=[i for i in range(640) if trans[s][y]>>i&1];print(len(q),*q,file=f)
