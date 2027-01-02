"""Exact decimal replay of rank alias fingerprint; no all-time assertion."""
import sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)

def family(m,k,pad_first=0,pad_last=0):
    Q=10**m; L=(k+1)*m; I=[]
    def start(res):
        if not I:return 0
        p,l,_=I[-1];H=p+l
        return H+(2+(res-H//m-2)%k)*m
    for j in range(k):
        p=start(j);l=L+pad_first*k*m if j==0 else L
        I.extend([(p,l,Q),(p+l,L,Q+1)])
    for j in list(range(1,k))+[0]:
        l=L+pad_last*k*m if j==0 else L
        I.append((start(j),l,Q+10**(m-1)+12 if j==0 else Q+2))
    return I

def decode(N):
    a=list(map(int,str(N)[::-1]));q=[x+y for x,y in zip(a,a[::-1])]
    m=next(i for i,x in enumerate(q) if x>=9)
    h=next(i for i in range(m+1,len(q)) if q[i]!=18)
    return m,h,q

def test():
    cases=0
    for m in range(3,13):
      for k in range(2,10):
       for a,b in [(0,0),(1,0),(0,1),(2,1),(1,2),(3,3)]:
        I=family(m,k,a,b);N=sum(B*(10**l-1)*10**p for p,l,B in I)
        H=I[-1][0]+I[-1][1];W=H+m+1
        R=int(str(N)[::-1]);M=N+R
        mm,h,q=decode(N)
        assert mm==m and h==min(I[0][1],I[-1][1]),(m,k,a,b,h)
        assert q[m]==10 and q[h]<=17 and len(str(N))==len(str(M))==W
        assert N!=R and str(M)!=str(M)[::-1] and M%(10**(m*k)-1)==0
        cases+=1
    print('PASS',cases,'literal rank edges and exact decoded prefixes, including unequal length padding')
if __name__=='__main__':test()
