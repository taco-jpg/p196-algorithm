"""Exact coprime-loop rank-neutral physical insertion; no all-time certificate."""
import sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
from temporal_cap_certificate import graph,folded,ports,seed
CAP=[0,3,7,12,35,82,167,268,390,492,610,712,821]
A=[935,1043,1156,1259,1352,1468,1606,1790,1987,2223,2502,2774,3019,3178,3273,3364,3453,3556,3644,3780,3959,4167,4559,5073,5594,6111,6674,7109,7520,7984,8554,9089,9629,10107,10531,10949,11354,11773,12058,12461,12893,13412,14062,14641,15095,610,712,821]
B=[935,1043,1156,1259,1352,1468,1606,1790,1987,2223,2502,2774,3019,3178,3273,3364,3453,3556,3643,3769,3947,4158,4544,5066,5588,6100,6666,7101,7514,7980,8547,9073,9606,10072,10501,10911,11321,11746,12121,12521,12960,13491,7773,8343,8874,9410,9926,10343,10779,11191,11608,12001,12388,12814,13312,13934,14532,15019,15443,15834,16191]
def val(row):
 n=0
 for d in row:n=10*n+d
 return n

def rows(P,ids,t):return [P[i][t%8][0] for i in ids]
def check_at(P,ids,q,u,v,t,start):
 for j,k in enumerate(ids,start):
  z=P[k][t%8];assert (q[j],u[j+1],v[j])==z[:3] and z[3]&(1<<v[j+1])

def split(q,alternate=False):
 lo=[max(0,x-9) for x in q];hi=[min(9,x) for x in q]
 need=(-sum(lo))%9
 for i in range(len(q)):
  d=min(need,hi[i]-lo[i]);lo[i]+=d;need-=d
 assert need==0 and sum(lo)%9==0
 if alternate:
  ij=next(((i,j) for i in range(len(q)) for j in range(len(q)) if i!=j and lo[i]>max(0,q[i]-9) and lo[j]<hi[j]),None)
  if ij is None:
   need=9
   for j in range(len(q)):
    d=min(need,hi[j]-lo[j]);lo[j]+=d;need-=d
   assert need==0
  else:
   i,j=ij;lo[i]-=1;lo[j]+=1
 other=[x-y for x,y in zip(q,lo)];assert sum(other)%9==0
 return lo,other

def test(P,E):
 assert CAP[0]==0 and len(A)==48 and len(B)==61 and A[0]==B[0]==935
 for S in (CAP+[935],A+[935],B+[935]):assert all(b in E[a] for a,b in zip(S,S[1:]))
 for S,expected in [(A,[378,396,504,468,486,468,360,396]),(B,[486,504,630,594,621,612,477,540])]:assert [sum(rows(P,S,t)) for t in range(8)]==expected and all(s%9==0 for s in expected)
 baseids=CAP+A*4;cut=len(CAP)+len(A);left=rows(P,baseids,0);base=seed(left,None);s0=str(base);hist=[];n=base
 for t in range(9):
  s=str(n);q=folded(s);u,v=ports(q);check_at(P,[baseids[cut-1],baseids[cut]],q,u,v,t,cut-1)
  assert q[0]==(17 if t%2==0 else 8) and any(x%2 for x in q[:len(CAP)])
  hist.append((n,q,u,v))
  if t<8:n+=int(s[::-1]);assert len(str(n))-len(s)==(t%2==0)
 for r in range(2,13):
  a=(-47)%r or r;b=37%r or r
  W=A*a+B*b;Wr=B*b+A*a;assert len(W)%r==1 and len(Wr)==len(W) and W!=Wr
  modulus=10**r-1
  for ids in (W,Wr):
   for t in range(8):
    z=rows(P,ids,t);assert sum(z)%9==0 and val(z*r)%modulus==0 and val(z[::-1]*r)%modulus==0
   x,y=split(rows(P,ids,0));xx,yy=split(rows(P,ids,0),True);assert (x,y)!=(xx,yy)
   def ins(x,y):return int(s0[:cut]+''.join(map(str,x*r))+s0[cut:-cut]+''.join(map(str,y[::-1]*r))+s0[-cut:])
   n=ins(x,y);n2=ins(xx,yy);assert n!=n2 and n%(modulus)==n2%modulus==base%modulus
   assert n+int(str(n)[::-1])==n2+int(str(n2)[::-1])
   for t in range(9):
    s=str(n);q=folded(s);old,oq,ou,ov=hist[t];add=rows(P,ids,t)*r
    assert q==oq[:cut]+add+oq[cut:-cut]+add[::-1]+oq[-cut:]
    u,v=ports(q);check_at(P,ids*r,q,u,v,t,cut)
    k=len(add)
    assert u[0]==v[-1]==0 and len(s)==len(str(old))+2*k and n%modulus==old%modulus and s!=s[::-1]
    for j in range(len(oq)):
     jj=j+(k if j>=cut else 0)+(k if j>=len(oq)-cut else 0)
     assert (u[jj+1],v[jj])==(ou[j+1],ov[j])
    if t<8:n+=int(s[::-1]);assert len(str(n))-len(s)==(t%2==0)
 print('PASS 22 layouts, 198 physical states, rank-neutral split aliases and all actual carry/width checks; arbitrary-rank proof separate')
if __name__=='__main__':test(*graph())
