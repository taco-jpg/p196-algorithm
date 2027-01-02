import random
random.seed(20)
def fold(k,m):
 s=str(k).zfill(m)[::-1]; return tuple((int(s[i]),int(s[-1-i])) for i in range(m//2))
checks=0; grow=0; nonconst=0
for _ in range(20000):
 a,b,c,d=[random.randrange(10) for _ in range(4)];r=35
 low=[a,c]*r; high=[b,d]*r
 P=[(random.randrange(10),random.randrange(10)) for _ in range(3)]
 S=[(random.randrange(10),random.randrange(10)) for _ in range(3)]
 pairs=P+list(zip(low,high))+S;z=random.choice([-1,*range(10)])
 little=[x for x,y in pairs]+([z] if z>=0 else [])+[y for x,y in pairs[::-1]]
 k=int(''.join(map(str,little[::-1])));n=11*k;m=len(little)
 if len(str(n))!=m+1: continue
 n1=n+int(str(n)[::-1]);m1=len(str(n1))-1
 n2=n1+int(str(n1)[::-1]);m2=len(str(n2))-1
 w1=fold(n1//11,m1);w2=fold(n2//11,m2)
 assert len(set(w1[20:50:2]))==len(set(w1[21:50:2]))==1
 if m1==m+1:
  grow+=1; assert len(set(w2[20:50]))==1
  nonconst+=len(set(w1[20:50]))>1
 checks+=1
print(checks,grow,nonconst)
