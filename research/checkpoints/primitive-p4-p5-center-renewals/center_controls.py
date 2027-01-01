"""Independent ordinary-decimal phase controls and exact true-center update.
Run Python 3.11+: python center_controls.py
No Lean or all-time finite-seed claim."""
import sys
sys.set_int_max_str_digits(0)
def parse(s): return tuple(ord(x)-48 for x in s)
I=[["6<<6","=55=","7;;7","?33?","<969","49>9",":989","09B9",":88:","1AA1","3??3","7;;7",">949","89:9","B909","@929"],["8::8","A11A","?33?",";77;","49>9",":989","09B9","29@9","<66<","5==5",";77;","3??3","69<9",">949","89:9","B909"],["27<63","4?4=6","9::6=","021>7","236<7","46=4?","9=6::","07>12"],["@?<6;","><5>3","95<88","B;4A@","@;6<?",">3>5<","988<5","B@A4;"]]
C=[[-1,-1,-1,-1,12,4,10,0,-1,-1,-1,-1,14,8,18,16],[-1,-1,-1,-1,4,10,0,2,-1,-1,-1,-1,6,14,8,18],[6,12,4,10,-1,-1,-1,-1],[-1,-1,-1,-1,12,6,14,8]]
D=[[""]*16,[""]*16,list("48B@8A?<"),list(":136>:02")]
O=list(map(parse,["5B481?405",":>=<97:45","1:859@09;","40A;9<292","81?4055B4","<97:45:>=","59@09;1:8",";9<29240A","4055B481?",":45:>=<97","09;1:859@","29240A;9<"]))
P=list(map(parse,[":4667<9@@=02:A70B65B4B>9>8<A:46405","15:<=:37>;4239?79?;>==>55=;;95::45","2;16817?939479:@9;4:889;;7439<119;","523<@2?:97B8?91>03:0AA933?87943392",":475=6;19@@B:9481702??977:A>B866B4","15;<9:83;6>@:0><98728<5A>89=>A><?=","2;3601A72>9>12959A>4A4<?9B97:@:6<8","527<03>?590934B;9?9:>:5<0A9@1>1>4A",":4?4179;;B0B69A40<02:1<42?0=4848:?","15::58A14;99?@7<4332324768648<<<97","2;11;A>39300<=@49664648><@<8A5659@","52333@97B60158=9B<<8<8A96>5B>;<;9<"]))
def realize(q,c):
    hi=[min(x,9) for x in q];lo=[x-y for x,y in zip(q,hi)]
    assert hi[0]>0 and (c<0 or c%2==0)
    return ''.join(map(str,hi+([] if c<0 else [c//2])+lo[::-1]))
def folded(s):
    return tuple(int(s[i])+int(s[-1-i]) for i in range(len(s)//2)),2*int(s[len(s)//2]) if len(s)%2 else -1
def expand(w,C,m):
    return tuple(w[i%len(w)] for i in range(-len(C)-m*len(w),-len(C)))+C
def incoming(w,k):
    j=-k-1
    while w[j%len(w)]==9:j-=1
    return w[j%len(w)]//10
def ringstep(w,g):
    p=len(w)
    def q(i):return w[i%p]
    def lo(i):
        j=i-1
        while q(j)==9:j-=1
        return q(j)//10
    def hi(i):
        j=i
        while q(j)==9:j+=1
        return q(j)//10
    return tuple((q(i)+lo(i))%10+((q(i-1)+hi(i))%10 if g else (q(i)+hi(i+1))%10) for i in range(p))
def centerstep(w,C,c,g):
    p=len(w);k=len(C);start=-k-p-2
    q=[w[i%p] if i<-k else C[i+k] for i in range(start,0)]
    n=len(q);L=[0]*(n+1);H=[0]*(n+1)
    j=start-1
    while w[j%p]==9:j-=1
    L[0]=w[j%p]//10
    for i,a in enumerate(q):L[i+1]=(a+L[i])//10
    H[n]=L[n] if c<0 else (c+L[n])//10
    for i in range(n-1,-1,-1):H[i]=(q[i]+H[i+1])//10
    v=ringstep(w,g)
    y=[(q[i]+L[i])%10+((q[i-1]+H[i])%10 if g else (q[i]+H[i+1])%10) for i in range(1,n)]
    delay=(q[-1]+H[n])%10;delta=int(g and c>=0)
    if g:
        if c>=0:y.append((c+L[n])%10+delay);c=-1
        else:c=2*delay
    elif c>=0:c=2*((c+L[n])%10)
    pos=0
    while pos<len(y) and y[pos]==v[(start+1+pos)%p]:pos+=1
    return tuple(v[(i+delta)%p] for i in range(p)),tuple(y[pos:]),c
n=0
for idx in range(4):
    arr=[(parse(w),parse(d),c) for w,d,c in zip(I[idx],D[idx],C[idx])]
    for t,(w,C0,c) in enumerate(arr):
        g=int(t%4==3);v,D0,d=arr[(t+1)%len(arr)]
        assert centerstep(w,C0,c,g)==(v,D0,d)
        assert any(x>9 for x in w) and any(x not in (0,11) for x in w)
        for m in (2,3,11,53):
            q=(12 if g else 2,18 if incoming(w,len(C0)) else 0)+expand(w,C0,m)
            s=realize(q,c);out=str(int(s)+int(s[::-1]));r,z=folded(out)
            assert len(out)==len(s)+g and z==d
            expected=expand(v,D0,m-1)
            assert r[-len(expected):]==expected
            assert out!=out[::-1]
            n+=1
assert n==192
print('independent decimal true-center controls',n)
n=0
for t in range(12):
    g=int(t%4==0)
    assert ringstep(O[t],g)==O[(t+1)%12]
    for m in (3,4,11,53):
        q=P[t]+O[t]*m;s=realize(q,-1);out=str(int(s)+int(s[::-1]));r,z=folded(out)
        assert len(out)==len(s)+g
        expected=P[(t+1)%12]+O[(t+1)%12]*(m-1)
        assert r[:len(expected)]==expected
        n+=1
assert n==48
print('independent original P34 exterior controls',n)
