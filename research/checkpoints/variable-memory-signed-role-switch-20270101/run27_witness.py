# Same local G and signed retention as run26; explicit word, not seed grid.
from functools import lru_cache
S=tuple((p,a,b) for p in range(19) for a in range(2) for b in range(2) if (p<=9 if a==0 else p>=9))
@lru_cache(None)
def G(s,v):
 p,a,b=s
 return tuple((r,c,d) for d in range(2) for r in range(19) if (c:=(r+a)//10)>=0 and (p+d)//10==b and r+a+p+d==v+10*(b+c))
@lru_cache(None)
def B(s,v):return tuple(z for z in S if s in G(z,v))
def run(st,w):
 for v in w:st={z for x in st for z in G(x,v)}
 return st
def valid(a,b,e,A,B,E):
 q=(A,a+B,b);t=9+10*E-e
 return max(q)<=18 and sum(max(0,z-9) for z in q)<=t<=sum(min(9,z) for z in q)
def advance(a,b,A,B,ca):
 af,bf,ar,br=ca;ao=(a+af)//10;bo=(B+bf)//10
 if a+B>18 or ao+bo>1 or (a+B+af+bf)//10!=ao+bo:return ()
 return tuple((ao,bo,an,bn) for an in (0,1) for bn in (0,1) if (a+an)//10==ar and (B+bn)//10==br and ar+br<=1 and (a+B+an+bn)//10==ar+br)
def nxt(st,label):
 hi,lo,o,a,b,e,j,ca=st;A,Bv,E=label;J=1-j
 if A+Bv!=9+9*E+5*(-1)**J or (not J and E) or not valid(a,b,e,A,Bv,E):return ()
 return tuple((hh,ll,oo,A,Bv,E,J,c) for c in advance(a,b,A,Bv,ca) for hh in G(hi,A) for ll in B(lo,Bv) for oo in G(o,a+Bv))
def word(st,w):
 for label in w:st={y for x in st for y in nxt(x,label)}
 return st
def accept(st):
 hi,lo,o,a,b,e,j,ca=st
 return j==1 and valid(a,b,e,7,7,0) and any(bf==(7+af)//10 and ar==(7+br)//10 for af,bf,ar,br in advance(a,b,7,7,ca)) and lo in G(hi,7) and any(r%2==0 and c==d for r,c,d in G(o,a+7))
P=[(10,4,0),(0,4,0),(4,10,0),(3,1,0),(3,11,0),(3,10,1),(4,10,0)]
U=[(4,9,1),(4,10,0),(4,0,0),(4,10,0)]
V=[(4,9,1),(4,10,0),(3,1,0),(10,4,0),(9,4,1),(11,3,0),(10,3,1),(10,4,0),(9,4,1),(10,4,0),(10,3,1),(10,4,0),(10,3,1)]
initial={((9,0,1),p,o,10,4,0,0,(0,0,1,br)) for l in S for p in B(l,4) for o in run({l},[4,14,4,4]) for br in (0,1)}
ports=[x for x in sorted(word(initial,P[1:])) if x in word({x},U) and any(accept(y) for y in word({x},V))];assert ports
print('pump ports',ports)
def val(a):return sum(x*10**i for i,x in enumerate(a))
def rev(n):return int(str(n)[::-1])
def T(n):return n+rev(n)
def carries(a):
 c=0;out=[]
 for x in a:c=(x+c)//10;out.append(c)
 return out
def make(path):
 h=len(path);s=2*h+4;u=s+1;L=3*s-2;R=10**s
 a=[x[0] for x in path]+[7]+[x[1] for x in path[::-1]];e=[x[2] for x in path]+[0]+[x[2] for x in path[::-1]]+[0]*3
 p=a+[4,14,4]+a[::-1];q=[0]*L
 for i,x in enumerate(p):q[i]+=x;q[i+u]+=x
 assert q==q[::-1] and max(q)<=18
 C=carries(q);D=carries(p);assert C==[(D[i] if i<len(D) else 0)+(D[i-u] if 0<=i-u<len(D) else 0) for i in range(L)]
 t=[9+10*x-e[j-1] for j,x in enumerate(e)];d=[0]*L
 for j in range(s):
  b=(L-1-j)%s
  if j>b:continue
  ix=list(range(j,L,s));low=[max(0,q[i]-9) for i in ix];high=[min(9,q[i]) for i in ix];left=t[j]-sum(low)
  assert left>=0,(j,low,t[j])
  for i,l,r in zip(ix,low,high):
   d[i]=l+min(left,r-l);left-=d[i]-l;d[L-1-i]=q[i]-d[i]
  assert left==0
 N=val(d);Y=val(q);P=val(p);assert N%(R-1)==0 and T(N)==Y and len(str(N))==L and T(Y)==(10**u+1)*T(P)
 Hq=N//(R-1);assert P>Hq,(P,Hq)
 # Extract a G inverse path for the actual raw tape.
 states={(9,0,1):[]}
 for v in q[1:L//2]:states={z:hist+[z] for x,hist in states.items() for z in G(x,v)}
 end,hist=next((x,hist) for x,hist in states.items() if x[0]%2==0 and x[1]==x[2]);raw=[9]+[x[0] for x in hist];raw=raw+raw[-2::-1]
 # G inverse constraints are on q, the raw sum of N; not on N's actual digits!
 # Construct X with T(X) having raw tape q, if its output digits can be a signed split of q.
 # Inversion of raw q means T(X) has pair sums q; need reconstruct its output digit tape using carry recurrence.
 w=[0]*len(raw)
 for i in range(len(raw)//2):w[i]=min(9,raw[i]);w[-1-i]=raw[i]-w[i]
 w[len(raw)//2]=raw[len(raw)//2]//2
 if w[-1]==0:w[-1]=1;w[0]-=1
 X=val(w);N2=T(X);assert len(str(N2))==L and len(str(X))==L-1
 ds=list(map(int,str(N2)[::-1]));assert [x+y for x,y in zip(ds,ds[::-1])]==q
 assert T(N2)==Y
 # A fixed two-lane alias move preserving all residue totals.
 for j in range(1,s-4):
  i=j;v=j+s
  if d[i]>0 and d[v]<9 and d[L-1-i]<9 and d[L-1-v]>0:
   dm=d.copy()
   for k,delta in [(i,-1),(v,1),(L-1-i,1),(L-1-v,-1)]:dm[k]+=delta
   M=val(dm);
   if not (T(M)==Y and (M-N)%(R-1)==0 and ((M-N)//(R-1))%9==2 and P>M//(R-1)):continue
   print('alias residue',j,'leading',str(N)[:8],str(M)[:8],str(Y)[:8]);break
 else:raise AssertionError('no alias')
 w=[0]*L
 for i,x in enumerate(map(int,str(Hq)[::-1])):w[i]-=x;w[i+s]+=x
 c=carries(w);assert c==[-1]*s+[-x for x in e]+[0]*(L-2*s)
 F=val(c[::-1])//10;assert Y==(R-1)*(Hq-rev(Hq))-99*F
 print('actual',s,'rank source',N%(R-1),'ancestor alias rank',N2%(R-1),'safe',all(x!=rev(x) for x in (X,N2,N,Y,T(Y),T(T(Y)))),'quotient',P>Hq)
 assert all(x!=rev(x) for x in (X,N2,N,M,Y,T(Y),T(T(Y))))
 return N,N2,X,Y

for k in (0,1,2):make(P+U*k+V)
