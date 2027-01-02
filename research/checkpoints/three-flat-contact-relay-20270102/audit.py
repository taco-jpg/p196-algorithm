from functools import lru_cache
CAL='FFFGGFFFFG'
P=[1,3,15,12,12,8,1,15,2,1,4,14,14,5,12,7,12,10,10,12,2,10,2,15,17,7,13,2,7,10,17,17,0,5,15,12,4,8,0,17,12,7,0,18,1,13,0,5,9]
C=[15,2,12,9,10,0,11,0,3,10,12,5,1,0,5,7,12,4,9,15,12,5,4,15,1,17,14,9,9,12,12,2,13,7,10,13,1,0,2,13,4,9,15,10,2,12,7,10,17,2,7,10,17,11,12,10,5,4]
T=[15,2,12,9,10,0,11,0,4,12,7,12,10,11,2,5,17,16,8]
R=(10,30,0,0,6,20,10,0,10,32)
V=(10,20,20,24,35,0,30,30,20,26)
I=tuple(11 if g=='G' else 0 for g in CAL)
def lo(s):return s//20
def hi(s):return s//10%2
def z(s):return s%10
@lru_cache(None)
def moves(s,x,g):
 return tuple((20*((x+lo(s))//10)+10*H+((x+H)%10 if g else 0),(z(s) if g else (x+H)%10,(x+lo(s))%10)) for H in range(2) if (x+H)//10==hi(s))
def edges(s,x,start=0):
 if not s:
  yield (),x,();return
 for u,p in moves(s[0],x,CAL[start]=='G'):
  for v,y,h in edges(s[1:],sum(p),start+1):yield (u,)+v,y,(p,)+h
def walk(s,w,off,end):
 A={s:[]}
 for i,x in enumerate(w):
  y=[8,10,4][off+i] if off+i<3 else 9
  A={v:h+[p] for u,h in A.items() for v,a,p in edges(u,x) if a==y}
 return A[end]
h=walk(I,P,0,R);walk(R,C,len(P),R);walk(R,T,len(P),V)
mis=[next(i for i,row in enumerate(h) if row[k][0]!=row[k][1]) for k in range(len(CAL))]
d=5;centers=[d]
for s in V[:3]:
 a=2*d+lo(s);assert a//10==hi(s);d=a%10;centers.append(d)
s=V[3];a=2*d+lo(s);assert a//10==hi(s);extra=z(s)+a%10
joins=[]
for w,y,_ in edges(V[4:],extra,4):
 if y!=9 or lo(w[0])!=hi(w[0]):continue
 d=z(w[0]);c=[d]
 for s in w[1:5]:
  a=2*d+lo(s)
  if a//10!=hi(s):break
  d=a%10;c.append(d)
 else:
  s=w[5];a=2*d+lo(s)
  if a//10==hi(s) and z(s)+a%10==9:joins.append((w,c))
assert joins
alt=lambda w:sum((-1)**i*x for i,x in enumerate(w))
base=alt(P+T)+5; slope=(-1)**len(P)*alt(C)
print('lengths',len(P),len(C),len(T),'alt',base,slope,'div11',[j for j in range(11) if (base+slope*j)%11==0],'mismatch',mis,'centers',centers,'extra',extra,'joins',joins)
for j in range(31):
 q=P+C*j+T;n=''.join(str(min(9,x)) for x in q)+'5'+''.join(str(max(0,x-9)) for x in q[::-1]);r=len(q)-1
 assert int(n)%11==(base+slope*j)%11
 for i,g in enumerate(CAL+'F'):
  assert n!=n[::-1]
  b=str(int(n)+int(n[::-1]));assert len(b)-len(n)==(g=='G');n=b
 assert n=='904'+'9'*(2*r)+'508',(j,r,n)
for g in (False,True):
 S={11 if g else 0}
 for i,q in enumerate(P):
  S={b for a in S for x in range(int(i==0),19) for b,p in moves(a,x,g) if sum(p)==q}
  print('inverse prefix',g,i+1,sorted(S))
  if not S:break
 assert not S
print('341 literal transitions passed')
