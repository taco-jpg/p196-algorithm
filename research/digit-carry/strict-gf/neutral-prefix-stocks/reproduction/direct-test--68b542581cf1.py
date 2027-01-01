import json
from itertools import product
P=[17,5,0,2,1,9,15,18,14,9,3,4,4,14,1,5,11,7,1,15,12,7,9,9,12,14,4,0,6,5,17]
H=[[17,5,0],[8,13,5],[17,6,11],[8,14,8],[17,8,17],[8,16,16],[17,13,14],[8,12,9]]
D=json.load(open('neutral.json'));W=D['w'];U=D['u'];A=W+U;B=U+W
assert A!=B and len(A)==len(B)==222 and sum(A)==sum(B)==9*222 and sum((-1)**i*x for i,x in enumerate(A))==sum((-1)**i*x for i,x in enumerate(B))==0
def realize(q):return int(''.join(str(min(9,x)) for x in q)+''.join(str(x-min(9,x)) for x in q[::-1]))
def fold(n):s=str(n);return [int(s[i])+int(s[-1-i]) for i in range(len(s)//2)]
def macro(n):
 for t in range(8):
  if fold(n)[:3]!=H[t]:return None
  m=n+int(str(n)[::-1]);assert m!=int(str(m)[::-1]);assert len(str(m))-len(str(n))==1-t%2;n=m
 if fold(n)[:3]!=H[0]:return None
 return n
# Compare each candidate's exact cap trace on all block words of length <=2.
results=[]; checks=0
for k in range(2):
 for cap in product(range(19),repeat=k):
  def trace(p):
   n=realize(p+list(cap));r=[]
   for t in range(4):
    m=macro(n)
    if m is None or fold(m)[:len(p)]!=p:break
    r.append(fold(m)[len(p):]);n=m
   return r
  ref=trace(P)
  for b in range(3):
   for w in product([A,B],repeat=b):
    assert trace(P+sum(w,[]))==ref;checks+=1
  if ref:results.append([cap,ref])
print('checks',checks,'accepted',results)
