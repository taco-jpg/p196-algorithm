"""Standalone direct carry check for the P34/p9 interface only.
No true center is supplied; no Lychrel existence conclusion.
"""
ROWS = [
(':4667<9@@=02:A70B65B4B>9>8<A:46405','5B481?405'),
('15:<=:37>;4239?79?;>==>55=;;95::45',':>=<97:45'),
('2;16817?939479:@9;4:889;;7439<119;','1:859@09;'),
('523<@2?:97B8?91>03:0AA933?87943392','40A;9<292'),
(':475=6;19@@B:9481702??977:A>B866B4','81?4055B4'),
('15;<9:83;6>@:0><98728<5A>89=>A><?=','<97:45:>='),
('2;3601A72>9>12959A>4A4<?9B97:@:6<8','59@09;1:8'),
('527<03>?590934B;9?9:>:5<0A9@1>1>4A',';9<29240A'),
(':4?4179;;B0B69A40<02:1<42?0=4848:?','4055B481?'),
('15::58A14;99?@7<4332324768648<<<97',':45:>=<97'),
('2;11;A>39300<=@49664648><@<8A5659@','09;1:859@'),
('52333@97B60158=9B<<8<8A96>5B>;<;9<','29240A;9<'),
]
def decode(s):return tuple(ord(x)-48 for x in s)
def check():
    am=bm=hm=0
    for t,(p,b) in enumerate(ROWS):
        P,B=decode(p),decode(b);Q=P+B;g=int(t%4==0);k=len(P);n=len(Q)
        assert k==34 and len(B)==9 and Q[0]>0
        assert all(0<=q<=18 for q in Q)
        assert all(max(w)>9 and any(x not in (0,11) for x in w) for w in (P,B))
        # Periodic body has a non-9 entry in every phase.
        tail=next(int(q>9) for q in B if q!=9)
        A=[0];low=[]
        for q in Q:a,l=divmod(q+A[-1],10);A.append(a);low.append(l)
        C=[0]*(n+1);C[n]=tail;high=[0]*n
        for i in range(n-1,-1,-1):C[i],high[i]=divmod(Q[i]+C[i+1],10)
        assert C[0]==g
        assert A[k]==A[n] and C[k]==C[n]
        if g:assert high[k-1]==high[n-1]
        nxt=tuple(low[i]+((1 if i==0 else high[i-1]) if g else high[i]) for i in range(n))
        assert nxt==decode(''.join(ROWS[(t+1)%12]))
        am|=A[k]<<t;bm|=C[k]<<t
        if g:hm|=high[k-1]<<(4*(t//4))
    assert (am,bm,hm)==(3492,674,1349)
    print('All 12 exact physical prefix/body phases and periodic carry loops verified.')
    print('No true-center claim; no existence proof.')
if __name__=='__main__':check()
