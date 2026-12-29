from collections import deque
# Literal NativeVendorRows.lean definitions, no solver.
def raw(i):
 j=max(i-1,0); k=j%11
 return 0 if k==0 else 1,j//22,(j%22)//11,0 if k==0 else k-1
def stepfrom(g,c,e,p,a):
 for h in [0,1]:
  if (a+h)//10==e:
   cp=(a+c)//10; hi=(a+h)%10; lo=(a+c)%10
   yield ((1+22*cp+11*h) if not g else (2+22*cp+11*h+hi),lo+(hi if not g else p))
def stepRows(i,a):
 if not i:
  if a: yield from stepfrom(0,0,0,0,a); yield from stepfrom(1,0,1,1,a)
 else: yield from stepfrom(*raw(i),a)
def finishfrom(g,c,e,p,z):
 if not z:
  if c==e: yield None,0 if not g else p+1
 else:
  sm=2*(z-1)+c
  if sm//10==e:
   yield (None,sm%10+1) if not g else (sm%10+p,0)
def finishRows(i,z):
 if not i:
  if z not in [0,1]: yield from finishfrom(0,0,0,0,z); yield from finishfrom(1,0,1,1,z)
 else: yield from finishfrom(*raw(i),z)
def step(m,q):
 return (1 if q<=9 else 2 if q==11 else 3) if m==0 else (1 if q<=9 else 3) if m==1 else (2 if q in [0,11] else 3) if m==2 else 3
def bad(m,z):
 c=None if z==0 else 2*(z-1)
 return (not (m==0 and c in [None,0])) and ((m in [0,1] and (c is None or c<=9)) or (m==2 and (c is None or c in [0,11])))
def finish(i,a,o,z):
 return any((o,z) in list(finishRows(i,t)) for t in range(11) if not bad(a,t))
def moves(u):
 if u[0]!='r': return
 _,i,a=u
 for q in range(19):
  for j,o in stepRows(i,q):
   yield o,('r',j,step(a,q))
 for o in range(19):
  if finish(i,a,o,0): yield o,('e',)
 if i==0: yield 7,('s',)
def stop(u,z):
 if u[0]=='e': return z==0
 if u[0]=='s': return z==10
 return finish(u[1],u[2],None,z)
root=(('r',0,0),0); seen={root:([],[])}; pending=deque([root])
while pending:
 u,b=pending.popleft(); xs,ps=seen[u,b]
 for z in range(11):
  if stop(u,z) and bad(b,z):
   print('word',xs,'center',None if z==0 else 2*(z-1),'path',ps)
   print('terminal',u,b,z)
   raise SystemExit
 for q,v in moves(u):
  d=(v,step(b,q))
  if d not in seen: seen[d]=(xs+[q],ps+[v]); pending.append(d)
print('no clash')
