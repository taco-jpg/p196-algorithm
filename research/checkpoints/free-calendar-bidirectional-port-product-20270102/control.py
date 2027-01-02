import numpy as np,random
rng=random.Random(19620270102)
rows=[list(map(int,line.split())) for line in open('/tmp/core4.txt')]
p=np.load('/tmp/prefix11.npz');s=np.load('/tmp/restricted6.npz');pc,ph=p['cent'],p['head'];sc,sh=s['cent'],s['head'];a=np.bincount(pc,minlength=len(rows));b=np.bincount(sc,minlength=len(rows));cs=np.flatnonzero(a*b);pa=np.r_[0,np.cumsum(a)];sa=np.r_[0,np.cumsum(b)]
def digits(x,k):return [(int(x)//19**i)%19 for i in range(k)]
def norm(q,c=0):
 d=[]
 for x in q:c,z=divmod(x+c,10);d.append(z)
 return d,c
def number(d):return sum(x*10**i for i,x in enumerate(d))
def core(c):
 _,_,p,w,d,*_=rows[c];h=rows[c][7:7+w];return h+([2*d] if p else [])+h[::-1]
def fold(d):return [x+y for x,y in zip(d,d[::-1])]
checked=0;growth=[0,0]
for t in range(20000):
 c=int(rng.choice(cs));bb=rows[c][1];P=digits(ph[rng.randrange(pa[c],pa[c+1])],11);S=digits(sh[rng.randrange(sa[c],sa[c+1])],6)[::-1];A,l=norm(P);B,v=norm(S[::-1],1-bb);B=B[::-1];E,g=norm(P[::-1],v);E=E[::-1];F,bl=norm(S,l);cc=rows[c][5+g]
 if bl!=bb or (g and B[-1]!=9*bb) or cc<0:continue
 H=P+S;Hp=[x+y for x,y in zip(A+F,([1]+E+B) if g else (E+B))];C=core(c);D,_=norm(C,bb);W=fold(D+([9*bb] if g else []));r=0
 while len(W)>2 and W[0]==W[-1]==9:W=W[1:-1];r+=1
 assert W==core(cc)
 for k in (2,5,13):
  Q=H+[9]*k+C+[9]*k+H[::-1];d,gg=norm(Q);d+=([gg] if gg else []);assert gg==g and d[-1]>0 and d!=d[::-1];expected=Hp+[9]*(k+r)+W+[9]*(k+r)+Hp[::-1];assert fold(d)==expected;actual=number(d);assert actual+int(str(actual)[::-1])==number(expected);checked+=1;growth[g]+=1
print('controls',checked,'flat growth',growth)
