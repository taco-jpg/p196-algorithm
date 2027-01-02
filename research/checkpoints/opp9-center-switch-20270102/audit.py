W='GFGFFGFGFFFGFGFFGFFGF'
H=[15,2,1,18,11,1,12,8,18,10,13,14,1,16,7,8,2,4,9,10,9,1,8,1,12,9,17,15,10,14,1,8,17,16,4,1,9,9,9,7,18]
T=[1,7,6,3,13,7,16,2,18,2,0,17,14,12,7,4]
def center(x,g):
 k=len(x); Q=10**k; z=int(x)+int(x[::-1])-Q
 assert 0<=z<Q
 if g:return str(10*Q-1-z).zfill(k+1),0,1
 s=str(z).zfill(k);r=0
 while len(s)>=2 and int(s[0])+int(s[-1])==9:s=s[1:-1];r+=1
 assert len(s)>=2
 f=int(int(s[0])+int(s[-1])<9)
 if f:s=''.join(str(9-int(a)) for a in s)
 assert int(s[0])+int(s[-1])>9
 return s,r,f

def folded_prefix(q,g,h):
 a=[];l=0
 for v in q:l,d=divmod(v+l,10);a.append(d)
 b=[]
 for v in q[::-1]:h,d=divmod(v+h,10);b.append(d)
 b=b[::-1]
 return [x+y for x,y in zip(a,[1]+b[:-1] if g else b)],h

def fold(s):return [int(s[i])+int(s[-1-i]) for i in range(len(s)//2)]
def family(L,M):
 q=H+[0]*L+T+[9]*M; hi=[max(0,x-9) for x in q]; lo=[x-h for x,h in zip(q,hi)];return int(''.join(map(str,hi))+'8438'+''.join(map(str,lo[::-1])))
def audit(L,M,verbose=False):
 n=family(L,M);x0=len(H)+L+len(T)-1;y0=x0+1+M;mid=x0+M//2;X='8438';l=0
 for t in range(17):
  s=str(n);q=fold(s);x=max(i for i in range(mid) if q[i]!=9);y=min(i for i in range(mid,len(q)) if q[i]!=9)
  assert s!=s[::-1]; assert (q[x]>9)==bool(l) and (q[y]>9)!=bool(l)
  C=s[y:len(s)-y];assert (''.join(str(9-int(a)) for a in C) if l else C)==X
  nxt=n+int(s[::-1]);g=len(str(nxt))>len(s)
  if verbose:print(t,q[:3],x-x0,y-y0,len(C),X,'G' if g else 'F')
  if t==16:assert not g;assert q[0]==8;break
  assert g==(W[t]=='G');X,r,f=center(X,g);l^=f;n=nxt

def controlled():
 q=[0]*64+T+[9]*64;x0=79;l=0;X='8438';rr=0;G=0
 for t,c in enumerate(W):
  g=c=='G';q,h=folded_prefix(q,g,1-l);X,r,f=center(X,g);l^=f;rr+=r;G+=g
  x=max(i for i,v in enumerate(q) if v!=9);assert (q[x]>9)==bool(l)
  print(t+1,c,X,l,x-x0,rr,q[x])
 assert X=='8438' and rr==4 and G==8 and x-x0==4 and l==1
if __name__=='__main__':
 controlled();audit(64,64,True)
 for L in range(64,73):
  for M in range(64,73):audit(L,M)
 print('PASS: 81 seeds, 1296 matched literal transitions, 1377 nonpal rows; 21 controlled joint transitions')
